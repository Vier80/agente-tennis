"""Agente Tennis LA28

Legge le classifiche ATP e WTA (singolare e doppio), applica il sistema di qualificazione
ITF per i Giochi di Los Angeles 2028 e scrive la simulazione dei qualificati in un database
Notion. Parte solo a comando (nessun orario fisso).

Fonti delle classifiche:
  - WTA singolare e doppio: servizio dati ufficiale api.wtatennis.com
  - ATP singolare: classifica ufficiale pubblicata da live-tennis.eu
  - ATP doppio: classifica "live" di live-tennis.eu (non esiste la versione ufficiale)

Variabili: NOTION_TOKEN, NOTION_DATABASE_ID, DRY_RUN (true = solo prova),
MODALITA ("archivio" = le simulazioni vecchie restano, "sostituzione" = vengono archiviate).
"""
import os
import re
import sys
import time
import unicodedata
import difflib
from collections import Counter
from datetime import datetime
from itertools import combinations

import requests
from bs4 import BeautifulSoup

# ----------------------------------------------------------- regole ITF (LA28)
HOST = "USA"            # paese ospitante
NOC_SINGLES_MAX = 4     # max atleti per nazione in ciascun singolare
NOC_ATHLETES_MAX = 6    # max atleti per nazione e genere (singolare + doppio)
NOC_TEAMS_MAX = 2       # max coppie per nazione nel doppio
SINGLES_DIRECT = 56     # posti diretti nel singolare
ITF_RANK_LIMIT = 500    # ranking massimo per i posti ITF (continentali e campioni)
DOUBLES_TEAMS = 32      # coppie nel doppio
DOUBLES_DIRECT_FIRST = 24   # coppie ammesse con top 10 + ranking combinato
DOUBLES_TOP = 10        # primi del ranking di doppio ammessi direttamente
PARTNER_MAX = 300       # ranking massimo del partner (top 10 doppio) e della coppia ospitante
QUOTA_ATHLETES = 86     # atleti totali per genere (82 + 3 ospitante + 1 universality)
SINGLES_SLOTS = 64
CONTINENTAL_EVENTS = ["2026 Asian Games", "2027 Pan American Games",
                      "2027 African Games", "2027 Pacific Games"]
RESERVES_SINGLES = 8
RESERVES_DOUBLES = 6

UA = "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124 Safari/537.36"
ATP_SINGLES_URL = "https://live-tennis.eu/en/official-atp-ranking"
ATP_DOUBLES_URL = "https://live-tennis.eu/en/atp-doubles-live-ranking"

NOTION_TOKEN = os.getenv("NOTION_TOKEN", "").strip()
_raw_id = os.getenv("NOTION_DATABASE_ID", "").strip().replace("-", "")
_found = re.search(r"[0-9a-fA-F]{32}", _raw_id)
DATABASE_ID = _found.group(0) if _found else _raw_id
DRY_RUN = os.getenv("DRY_RUN", "").strip().lower() == "true"
MODALITA = os.getenv("MODALITA", "archivio").strip().lower()
NOTION_HEADERS = {
    "Authorization": f"Bearer {NOTION_TOKEN}",
    "Notion-Version": "2022-06-28",
    "Content-Type": "application/json",
}

# Colonne del database Notion (maiuscole/minuscole non contano)
COLUMNS = {
    "event": ["Evento"],
    "pos": ["Pos.", "Pos", "Posizione"],
    "noc": ["NOC"],
    "rank": ["Ranking"],
    "via": ["Via di qualificazione", "Via"],
    "details": ["Dettagli"],
    "sim": ["Simulazione"],
    "status": ["Stato"],
    "rankdate": ["Data classifica"],
}
OPTIONAL = {"details", "status", "rankdate"}


def die(msg):
    print(f"ERRORE: {msg}")
    sys.exit(1)


# ------------------------------------------------------------------ utilita'
def norm(s):
    s = unicodedata.normalize("NFKD", s or "")
    s = "".join(c for c in s if not unicodedata.combining(c))
    s = re.sub(r"[^A-Za-z ]", " ", s).casefold()
    return " ".join(sorted(s.split()))   # ordine delle parole irrilevante: "Wang Xiyu" = "Xiyu Wang"


def read_lines(path):
    if not os.path.exists(path):
        return []
    with open(path, encoding="utf-8") as f:
        return [r.strip() for r in f if r.strip() and not r.strip().startswith("#")]


def best(a):
    return min(x for x in (a["s"], a["d"]) if x)


def noc_of(a):
    return a["noc"] or "N/D"


def counted(noc):
    return noc not in ("", "N/D")


# --------------------------------------------------------- lettura classifiche
def fetch_wta(req, kind):
    """kind: rankSingles o rankDoubles. Restituisce ([(rank, nome, noc)], data)."""
    metric = "SINGLES" if kind == "rankSingles" else "DOUBLES"
    out, date = [], ""
    headers = {"User-Agent": UA, "Referer": "https://www.wtatennis.com/", "Origin": "https://www.wtatennis.com"}
    for page in range(0, 9):
        url = (f"https://api.wtatennis.com/tennis/players/ranked?page={page}&pageSize=100"
               f"&type={kind}&sort=asc&metric={metric}")
        r = req.get(url, headers=headers, timeout=60000)
        if r.status != 200:
            raise RuntimeError(f"WTA {kind} pagina {page}: risposta {r.status}")
        data = r.json()
        if not data:
            break
        for it in data:
            p = it.get("player") or {}
            rank = it.get("ranking")
            if rank and p.get("fullName"):
                out.append((int(rank), re.sub(r"\s+", " ", p["fullName"]).strip(), (p.get("countryCode") or "").strip()))
            date = date or (it.get("rankedAt") or "")[:10]
        if len(data) < 100 or len(out) >= 520:
            break
    return out, date


ATP_ROW_RE = re.compile(r"^(\d{1,4})\s+(.+?)\s+(?:(\d{2})\s+)?([A-Z]{3})\s+(\d[\d.,]*)\b")


ATP_TEXT_RE = re.compile(r"(?<![\d])(\d{1,4}) ([^\d]{3,40}?) (?:(\d{2}) )?([A-Z]{3}) (\d{3,5})(?!\d)")


UNPARSED = []


def clean_name(name):
    """Toglie i prefissi della tabella live (CH = best ranking, numeri = ranking nazionale)."""
    name = re.sub(r"\s+", " ", name).strip()
    while True:
        m = re.match(r"^(?:CH|NR|\d+|[=+\-]|T\d*)\s+(.+)$", name)
        if not m:
            return name
        name = m.group(1).strip()


def parse_live_tennis(html):
    """Legge la classifica dalle righe della tabella di live-tennis.eu."""
    soup = BeautifulSoup(html, "html.parser")
    rows, seen = [], set()
    for tr in soup.find_all("tr"):
        if tr.find("tr"):
            continue
        text = re.sub(r"\s+", " ", tr.get_text(" ", strip=True))
        m = ATP_ROW_RE.match(text)
        if not m:
            if re.match(r"^\d{1,4}\s", text) and len(text) < 200:
                UNPARSED.append(text)
            continue
        rank = int(m.group(1))
        name = clean_name(m.group(2))
        if (rank, name) in seen:
            continue
        seen.add((rank, name))
        rows.append((rank, name, m.group(4)))
    page_text = soup.get_text(" ", strip=True)
    if len(rows) < 100:
        # piano B: cerca le righe nel testo completo della pagina
        for m in ATP_TEXT_RE.finditer(re.sub(r"\s+", " ", page_text)):
            rank = int(m.group(1))
            name = clean_name(m.group(2))
            if (rank, name) in seen:
                continue
            seen.add((rank, name))
            rows.append((rank, name, m.group(4)))
    rows.sort()
    date = ""
    d = re.search(r"Last update\s*:?\s*(?:[A-Za-z]+,\s*)?([A-Za-z]+)\s+(\d{1,2}),?\s*(\d{4})", page_text)
    if d:
        try:
            date = datetime.strptime(f"{d.group(1)} {d.group(2)} {d.group(3)}", "%B %d %Y").strftime("%Y-%m-%d")
        except ValueError:
            pass
    if not date:
        date = datetime.now().strftime("%Y-%m-%d")   # data non trovata: uso quella di oggi
    return rows, date


def fetch_atp(req, url):
    r = req.get(url, headers={"User-Agent": UA}, timeout=60000)
    if r.status != 200:
        raise RuntimeError(f"{url}: risposta {r.status}")
    return parse_live_tennis(r.text())


def load_rankings():
    from playwright.sync_api import sync_playwright
    data = {}
    with sync_playwright() as p:
        req = p.request.new_context()
        try:
            for gender, fetcher in (("M", "atp"), ("F", "wta")):
                if fetcher == "atp":
                    s, sd = fetch_atp(req, ATP_SINGLES_URL)
                    d, dd = fetch_atp(req, ATP_DOUBLES_URL)
                    note_d = "ATP doppio: classifica LIVE (live-tennis.eu), non quella ufficiale"
                else:
                    s, sd = fetch_wta(req, "rankSingles")
                    d, dd = fetch_wta(req, "rankDoubles")
                    note_d = ""
                data[gender] = {"singles": s, "doubles": d, "s_date": sd, "d_date": dd, "note_d": note_d}
        finally:
            req.dispose()
    return data


# ------------------------------------------------------------ configurazione
def load_config():
    excluded = {}
    for ln in read_lines("esclusi.txt"):
        name = ln.split(";")[0].strip()
        excluded[norm(name)] = name
    overrides = {}
    for ln in read_lines("nazioni.txt"):
        parts = [x.strip() for x in ln.split(";")]
        if len(parts) >= 2 and parts[1]:
            overrides[norm(parts[0])] = (parts[0], parts[1].upper())
    champions = []
    for ln in read_lines("campioni.txt"):
        parts = [x.strip() for x in ln.split(";")]
        if len(parts) >= 2 and parts[1].isdigit():
            champions.append((parts[0], int(parts[1])))
    continental = {}
    for ln in read_lines("continentali.txt"):
        parts = [x.strip() for x in ln.split(";")]
        if len(parts) >= 4:
            ev, g, role, name = parts[0], parts[1].upper(), parts[2].lower(), parts[3]
            continental.setdefault((ev, g), []).append((role, name))
    return excluded, overrides, champions, continental


def build_athletes(singles, doubles, overrides, excluded, warnings):
    ath = {}
    for lst, field in ((singles, "s"), (doubles, "d")):
        for rank, name, noc in lst:
            k = norm(name)
            if not k or k in excluded:
                continue
            a = ath.setdefault(k, {"key": k, "name": name, "noc": noc, "s": None, "d": None})
            if a[field] is None:
                a[field] = rank
            if not a["noc"] and noc:
                a["noc"] = noc
    for k, (orig, noc) in overrides.items():
        if k in ath:
            ath[k]["noc"] = noc
    for k, name in excluded.items():
        pass
    return ath


def check_names(label, names, ath_by_gender, warnings):
    """Segnala i nomi dei file di configurazione che non si trovano nelle classifiche."""
    keys = set()
    for ath in ath_by_gender.values():
        keys |= set(ath)
    for name in names:
        if norm(name) not in keys:
            close = difflib.get_close_matches(norm(name), list(keys), n=2, cutoff=0.75)
            hint = f" (forse: {', '.join(close)})" if close else ""
            warnings.append(f"{label}: '{name}' non trovato nelle classifiche{hint}")


# ---------------------------------------------------------------- singolare
def take_direct(ranked, skip, counts, n):
    out, cnt = [], Counter(counts)
    for a in ranked:
        if len(out) >= n:
            break
        if a["key"] in skip:
            continue
        noc = noc_of(a)
        if counted(noc) and cnt[noc] >= NOC_SINGLES_MAX:
            continue
        out.append(a)
        if counted(noc):
            cnt[noc] += 1
    return out


def simulate_singles(gender, ath, champions, continental, notes):
    ranked = sorted((a for a in ath.values() if a["s"]), key=lambda a: a["s"])
    ev_name = "Men's Singles" if gender == "M" else "Women's Singles"
    rows = []

    # 1) posti continentali: vincitore (o, se non utilizzabile, il migliore piazzato dopo di lui)
    d1 = take_direct(ranked, set(), {}, SINGLES_DIRECT)
    d1_keys = {a["key"] for a in d1}
    d1_count = Counter(noc_of(a) for a in d1 if counted(noc_of(a)))
    cont_slots, used_cont = [], set()
    for ev in CONTINENTAL_EVENTS:
        lines = continental.get((ev, gender), [])
        if not any(r == "vincitore" for r, _ in lines):
            cont_slots.append((ev, None, "in attesa del torneo"))
            continue
        order = [x for x in lines if x[0] == "vincitore"] + [x for x in lines if x[0] == "finalista"]
        semis = []
        for r, nm in lines:
            if r == "semifinalista":
                a = ath.get(norm(nm))
                semis.append((a["s"] if a and a["s"] else 10 ** 6, r, nm))
        order += [(r, nm) for _, r, nm in sorted(semis)]
        chosen = None
        for role, nm in order:
            a = ath.get(norm(nm))
            if not a or not a["s"]:
                notes.append(f"{ev} ({gender}): {nm} non e' in classifica singolare, salto al successivo.")
                continue
            if a["s"] > ITF_RANK_LIMIT:
                notes.append(f"{ev} ({gender}): {nm} e' oltre il {ITF_RANK_LIMIT}o posto, salto al successivo.")
                continue
            if a["key"] in used_cont:
                continue
            cnt = d1_count.copy()
            if a["key"] in d1_keys:
                cnt[noc_of(a)] -= 1
            if counted(noc_of(a)) and cnt[noc_of(a)] >= NOC_SINGLES_MAX and a["key"] not in d1_keys:
                notes.append(f"{ev} ({gender}): quota {noc_of(a)} gia' piena, {nm} salta.")
                continue
            chosen = (a, role)
            break
        if chosen:
            a, role = chosen
            used_cont.add(a["key"])
            tag = "" if role == "vincitore" else f" (riassegnato: {role})"
            cont_slots.append((ev, a, tag))
        else:
            cont_slots.append((ev, None, "nessun atleta utilizzabile"))

    cont_athletes = [a for _, a, _ in cont_slots if a]
    counts = Counter(noc_of(a) for a in cont_athletes if counted(noc_of(a)))

    # 2) posti diretti da classifica (56), al netto di chi entra per via continentale
    direct = take_direct(ranked, used_cont, counts, SINGLES_DIRECT)
    for a in direct:
        if counted(noc_of(a)):
            counts[noc_of(a)] += 1
    qualified = {a["key"] for a in direct} | used_cont

    # 3) posto paese ospitante
    host_a, host_note = None, ""
    if any(noc_of(a) == HOST for a in direct + cont_athletes):
        host_note = " (riassegnato: un atleta USA e' gia' qualificato)"
        for a in ranked:
            if a["key"] in qualified:
                continue
            if counted(noc_of(a)) and counts[noc_of(a)] >= NOC_SINGLES_MAX:
                continue
            host_a = a
            break
    else:
        for a in ranked:
            if noc_of(a) == HOST and a["key"] not in qualified:
                host_a = a
                break
    if host_a:
        qualified.add(host_a["key"])
        if counted(noc_of(host_a)):
            counts[noc_of(host_a)] += 1

    # 4) due posti per campioni olimpici / dello Slam
    cands = []
    for name, titles in champions:
        a = ath.get(norm(name))
        if not a or not a["s"] or a["key"] in qualified:
            continue
        if a["s"] > ITF_RANK_LIMIT:
            continue
        if counted(noc_of(a)) and counts[noc_of(a)] >= NOC_SINGLES_MAX:
            continue
        cands.append((-titles, a["s"], titles, a))
    cands.sort(key=lambda x: (x[0], x[1]))
    champs = []
    for _, _, titles, a in cands[:2]:
        champs.append((a, f"Campione Slam/olimpico ({titles} titol{'o' if titles == 1 else 'i'})"))
        qualified.add(a["key"])
        if counted(noc_of(a)):
            counts[noc_of(a)] += 1
    while len(champs) < 2:
        nxt = None
        for a in ranked:
            if a["key"] in qualified:
                continue
            if counted(noc_of(a)) and counts[noc_of(a)] >= NOC_SINGLES_MAX:
                continue
            nxt = a
            break
        if not nxt:
            break
        champs.append((nxt, "Posto campioni riassegnato (primo escluso in classifica)"))
        qualified.add(nxt["key"])
        if counted(noc_of(nxt)):
            counts[noc_of(nxt)] += 1

    # --- righe di output, nell'ordine del regolamento
    pos = 0

    def add(a, via, status="Qualificato", extra=""):
        nonlocal pos
        pos += 1
        rows.append({
            "event": ev_name, "pos": pos, "name": a["name"] if a else "(da assegnare)",
            "noc": noc_of(a) if a else "", "rank": a["s"] if a else None,
            "via": via, "status": status,
            "details": (extra or (f"singolare {a['s']}" + (f", doppio {a['d']}" if a["d"] else "")) if a else extra),
        })

    for a in direct:
        add(a, "Ammissione diretta (ranking singolare)")
    if host_a:
        add(host_a, "Paese ospitante" + host_note)
    else:
        add(None, "Paese ospitante", "In attesa", "nessun atleta disponibile")
    for ev, a, tag in cont_slots:
        if a:
            add(a, f"Continentale - {ev}{tag}")
        else:
            add(None, f"Continentale - {ev}", "In attesa", tag)
    for a, via in champs:
        add(a, via)
    add(None, "Universality", "In attesa", "assegnato dal CIO su richiesta delle nazioni: non simulabile")

    # riserve: i primi esclusi in classifica
    res, cnt2 = [], counts.copy()
    for a in ranked:
        if len(res) >= RESERVES_SINGLES:
            break
        if a["key"] in qualified:
            continue
        if counted(noc_of(a)) and cnt2[noc_of(a)] >= NOC_SINGLES_MAX:
            continue
        res.append(a)
        if counted(noc_of(a)):
            cnt2[noc_of(a)] += 1
    for i, a in enumerate(res, 1):
        rows.append({"event": ev_name, "pos": 100 + i, "name": a["name"], "noc": noc_of(a), "rank": a["s"],
                     "via": f"Prima riserva n.{i}" if i == 1 else f"Riserva n.{i}", "status": "Riserva",
                     "details": f"singolare {a['s']}"})
    return rows, qualified


# -------------------------------------------------------------------- doppio
def top10_ok(a, b):
    return bool((a["d"] and a["d"] <= DOUBLES_TOP and best(b) <= PARTNER_MAX)
                or (b["d"] and b["d"] <= DOUBLES_TOP and best(a) <= PARTNER_MAX))


def noc_teams(members, singles_keys):
    """Le (al massimo) due coppie migliori che una nazione puo' nominare."""
    members = sorted(members, key=best)[:10]
    cands = []
    for a, b in combinations(members, 2):
        flag = top10_ok(a, b)
        cands.append((0 if flag else 1, best(a) + best(b), a, b, flag))
    cands.sort(key=lambda x: (x[0], x[1], x[2]["key"], x[3]["key"]))
    chosen, used, dbl_only = [], set(), set()
    for _, comb, a, b, flag in cands:
        if len(chosen) >= NOC_TEAMS_MAX:
            break
        if a["key"] in used or b["key"] in used:
            continue
        new = {a["key"], b["key"]} - singles_keys
        if len(singles_keys | dbl_only | new) > NOC_ATHLETES_MAX:
            continue
        chosen.append({"a": a, "b": b, "noc": noc_of(a), "comb": comb, "flag": flag,
                       "keys": {a["key"], b["key"]}})
        used |= {a["key"], b["key"]}
        dbl_only |= new
    return chosen


def simulate_doubles(gender, ath, singles_keys, notes):
    ev_name = "Men's Doubles" if gender == "M" else "Women's Doubles"
    by_noc = {}
    for a in ath.values():
        if counted(noc_of(a)) and (a["s"] or a["d"]):
            by_noc.setdefault(noc_of(a), []).append(a)
    teams = []
    for noc, members in by_noc.items():
        s_keys = {a["key"] for a in members if a["key"] in singles_keys}
        teams += noc_teams(members, s_keys)
    for t in teams:
        t["new"] = t["keys"] - singles_keys

    sel, sel_ids, via = [], set(), {}

    def add(t, why):
        sel.append(t)
        sel_ids.add(id(t))
        via[id(t)] = why

    flagged = sorted((t for t in teams if t["flag"]), key=lambda t: (t["comb"], t["a"]["key"]))
    for t in flagged:
        add(t, f"Top {DOUBLES_TOP} ranking doppio")
    rest = sorted((t for t in teams if not t["flag"]), key=lambda t: (t["comb"], t["a"]["key"]))
    for t in rest:
        if len(sel) >= DOUBLES_DIRECT_FIRST:
            break
        add(t, "Ranking combinato")

    # posto paese ospitante
    us = [t for t in teams if t["noc"] == HOST]
    if any(id(t) in sel_ids for t in us):
        host_note = "posto paese ospitante non usato: una coppia USA e' gia' qualificata"
    else:
        ok = sorted((t for t in us if t["comb"] <= PARTNER_MAX), key=lambda t: t["comb"])
        host_note = "nessuna coppia USA con ranking combinato entro 300"
        if ok:
            add(ok[0], "Paese ospitante")
            host_note = ""
    if host_note:
        notes.append(f"{ev_name}: {host_note}")

    # fino a 86 atleti, poi priorita' al singolare
    def doubles_only(selection):
        s = set()
        for t in selection:
            s |= t["new"]
        return s

    total = SINGLES_SLOTS + len(doubles_only(sel))
    counted_new = doubles_only(sel)
    for t in sorted((t for t in teams if id(t) not in sel_ids), key=lambda t: (t["comb"], t["a"]["key"])):
        if len(sel) >= DOUBLES_TEAMS:
            break
        extra = t["new"] - counted_new
        if total + len(extra) > QUOTA_ATHLETES:
            continue
        add(t, "Ranking combinato (fino a 86 atleti)")
        counted_new |= extra
        total += len(extra)

    def priority(t):
        n_singles = len(t["keys"] & singles_keys)
        return (0 if n_singles == 2 else 1 if n_singles == 1 else 2, t["comb"], t["a"]["key"])

    remaining = sorted((t for t in teams if id(t) not in sel_ids), key=priority)
    for t in remaining:
        if len(sel) >= DOUBLES_TEAMS:
            break
        n = len(t["keys"] & singles_keys)
        add(t, "Priorita' al singolare" + (" (entrambi in singolare)" if n == 2 else
                                           " (uno in singolare)" if n == 1 else " (nessuno in singolare)"))
    reserves = [t for t in remaining if id(t) not in sel_ids][:RESERVES_DOUBLES]

    def team_row(t, pos, why, status):
        a, b = t["a"], t["b"]

        def tag(x):
            return f"{x['name']} (S{x['s'] or '-'}/D{x['d'] or '-'})"
        return {"event": ev_name, "pos": pos, "name": f"{a['name']} / {b['name']}", "noc": t["noc"],
                "rank": t["comb"], "via": why, "status": status,
                "details": f"{tag(a)} + {tag(b)}; somma dei migliori ranking = {t['comb']}"}

    # ordine di lettura: per ranking combinato
    sel_sorted = sorted(sel, key=lambda t: (t["comb"], t["a"]["key"]))
    tot = SINGLES_SLOTS + len(doubles_only(sel))
    rows = [team_row(t, i, via[id(t)], "Qualificato") for i, t in enumerate(sel_sorted, 1)]
    rows += [team_row(t, 100 + i, f"Riserva n.{i}", "Riserva") for i, t in enumerate(reserves, 1)]
    if len(sel) < DOUBLES_TEAMS:
        notes.append(f"{ev_name}: trovate solo {len(sel)} coppie su {DOUBLES_TEAMS}.")
    return rows


# ------------------------------------------------------------------- Notion
def notion(method, path, **kwargs):
    r = None
    for attempt in range(4):
        r = requests.request(method, "https://api.notion.com/v1" + path,
                             headers=NOTION_HEADERS, timeout=30, **kwargs)
        if r.status_code == 429 or r.status_code >= 500:
            time.sleep(float(r.headers.get("Retry-After", 2)) + attempt)
            continue
        break
    if not r.ok:
        raise RuntimeError(f"Notion ha risposto {r.status_code}: {r.text[:400]}")
    return r.json()


def read_schema():
    props = notion("GET", f"/databases/{DATABASE_ID}")["properties"]
    by_name = {n.strip().lower(): (n, p["type"]) for n, p in props.items()}
    mapping, missing = {}, []
    for key, options in COLUMNS.items():
        hit = next((by_name[o.lower()] for o in options if o.lower() in by_name), None)
        if hit:
            mapping[key] = hit
        elif key in OPTIONAL:
            print(f"Nota: nel database non c'e' la colonna '{options[0]}': quel dato non verra' scritto.")
        else:
            missing.append(options[0])
    titles = [(n, p["type"]) for n, p in props.items() if p["type"] == "title"]
    mapping["name"] = titles[0]
    if mapping["event"][0] == titles[0][0]:
        die("la colonna 'Evento' e' la colonna titolo del database, ma il titolo deve contenere il nome "
            "dell'atleta/coppia. Rinomina la colonna titolo (es. 'Atleta / Coppia') e crea 'Evento' "
            "come colonna di tipo Selezione.")
    if missing:
        die("nel database non trovo queste colonne: " + ", ".join(missing)
            + ". Colonne presenti: " + ", ".join(props.keys()))
    return mapping


def notion_value(ptype, value):
    if ptype == "number":
        return {"number": None if value in (None, "") else float(value)}
    value = "" if value is None else str(value)
    if ptype == "title":
        return {"title": [{"text": {"content": value[:2000]}}]}
    if ptype == "rich_text":
        return {"rich_text": [{"text": {"content": value[:2000]}}]}
    if ptype == "select":
        return {"select": {"name": value.replace(",", " ")[:100]} if value else None}
    if ptype == "date":
        return {"date": {"start": value} if value else None}
    raise RuntimeError(f"Tipo di colonna non gestito: {ptype}. Usa testo, numero, selezione o data.")


def archive_all_rows():
    cursor, n = None, 0
    while True:
        body = {"page_size": 100}
        if cursor:
            body["start_cursor"] = cursor
        data = notion("POST", f"/databases/{DATABASE_ID}/query", json=body)
        for page in data["results"]:
            notion("PATCH", f"/pages/{page['id']}", json={"archived": True})
            n += 1
            time.sleep(0.3)
        if not data.get("has_more"):
            return n
        cursor = data["next_cursor"]


def write_rows(mapping, rows, sim_label):
    done = errors = 0
    for r in rows:
        values = dict(r)
        values["sim"] = sim_label
        props = {}
        for key, (name, ptype) in mapping.items():
            props[name] = notion_value(ptype, values.get(key, ""))
        try:
            notion("POST", "/pages", json={"parent": {"database_id": DATABASE_ID}, "properties": props})
            done += 1
            if done % 50 == 0:
                print(f"  ... scritte {done} righe", flush=True)
            time.sleep(0.35)
        except RuntimeError as e:
            errors += 1
            print(f"  Errore su {r['name']}: {e}")
    return done, errors


# --------------------------------------------------------------------- main
def run_simulation(rank_data, excluded, overrides, champions, continental):
    warnings, notes = [], []
    ath_by_gender = {}
    for g in ("M", "F"):
        ath_by_gender[g] = build_athletes(rank_data[g]["singles"], rank_data[g]["doubles"],
                                          overrides, excluded, warnings)
    # controlli sui nomi scritti a mano
    full = {}
    for g in ("M", "F"):
        full[g] = build_athletes(rank_data[g]["singles"], rank_data[g]["doubles"], overrides, {}, warnings)
    check_names("esclusi.txt", list(excluded.values()), full, warnings)
    check_names("campioni.txt", [n for n, _ in champions], full, warnings)
    check_names("continentali.txt", [n for lines in continental.values() for _, n in lines], full, warnings)
    check_names("nazioni.txt", [o for o, _ in overrides.values()], full, warnings)

    all_rows = []
    for g in ("M", "F"):
        ath = ath_by_gender[g]
        s_rows, s_keys = simulate_singles(g, ath, champions, continental, notes)
        d_rows = simulate_doubles(g, ath, s_keys, notes)
        for r in s_rows + d_rows:
            r["gender"] = g
        all_rows += s_rows + d_rows
    return all_rows, warnings, notes


def print_rows(rows):
    current = None
    for r in rows:
        if r["event"] != current:
            current = r["event"]
            print(f"\n=== {current} ===")
        rk = r["rank"] if r["rank"] is not None else "-"
        print(f"{r['pos']:>3} | {r['name'][:45]:<45} | {r['noc']:<4} | {str(rk):>4} | {r['status']:<10} | {r['via']}")


def main():
    if not DRY_RUN and (not NOTION_TOKEN or not DATABASE_ID):
        die("mancano NOTION_TOKEN o NOTION_DATABASE_ID (controlla i Secrets su GitHub).")
    excluded, overrides, champions, continental = load_config()
    print(f"Configurazione: {len(excluded)} esclusi, {len(champions)} campioni, "
          f"{sum(len(v) for v in continental.values())} righe continentali, {len(overrides)} nazioni corrette.")

    print("Leggo le classifiche ATP e WTA ...")
    try:
        rank_data = load_rankings()
    except Exception as e:
        die(f"non riesco a leggere le classifiche: {type(e).__name__}: {e}")
    for g, label in (("M", "ATP"), ("F", "WTA")):
        d = rank_data[g]
        print(f"  {label} singolare: {len(d['singles'])} giocatori (classifica del {d['s_date'] or '?'}); "
              f"doppio: {len(d['doubles'])} giocatori (del {d['d_date'] or '?'})")
        for kind in ("singles", "doubles"):
            lst = d[kind]
            if len(lst) < (200 if kind == "singles" else 100):
                die(f"{label} {kind}: letti solo {len(lst)} giocatori, troppo pochi. "
                    f"Controlla il log della prova e dimmelo.")
            print(f"    {kind}: primi -> {lst[:2]} | ultimo -> {lst[-1]}")
            ranks = {x[0] for x in lst}
            miss = [i for i in range(1, 101) if i not in ranks]
            if miss:
                print(f"    ATTENZIONE {label} {kind}: nei primi 100 mancano le posizioni {miss}")
    if UNPARSED:
        print(f"Righe ATP non lette ({len(UNPARSED)}), le prime:")
        for t in UNPARSED[:8]:
            print("   ", t[:160])

    rows, warnings, notes = run_simulation(rank_data, excluded, overrides, champions, continental)
    for g, label in (("M", "ATP"), ("F", "WTA")):
        d = rank_data[g]
        for r in rows:
            if r["gender"] == g:
                r["rankdate"] = d["s_date"] if "Singles" in r["event"] else d["d_date"]
                if "Doubles" in r["event"] and d["note_d"] and r["status"] != "In attesa":
                    r["details"] = (r["details"] + " | " + d["note_d"]).strip(" |")

    print_rows(rows)
    print()
    for n in notes:
        print("NOTA:", n)
    for w in warnings:
        print("ATTENZIONE:", w)

    if DRY_RUN:
        print("\nProva terminata: non e' stato scritto nulla su Notion.")
        return
    mapping = read_schema()
    if MODALITA.startswith("sostit"):
        n = archive_all_rows()
        print(f"Modalita' sostituzione: archiviate {n} righe della simulazione precedente.")
    label = datetime.now().strftime("%Y-%m-%d %H:%M")
    done, errors = write_rows(mapping, rows, label)
    print(f"\nFatto. Righe scritte: {done}. Errori: {errors}. Simulazione: {label}.")
    if errors:
        sys.exit(1)


if __name__ == "__main__":
    code = 0
    try:
        main()
    except SystemExit as e:
        code = e.code if isinstance(e.code, int) else 1
    except Exception:
        import traceback
        traceback.print_exc()
        code = 1
    sys.stdout.flush()
    sys.stderr.flush()
    os._exit(code)
