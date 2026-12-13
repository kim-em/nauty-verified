import json, sys, glob, os, re
d = sys.argv[1]; out = sys.argv[2]
files = sorted(glob.glob(os.path.join(d, 'agent-*.jsonl')), key=os.path.getmtime)
hits = {}
for f in files:
    try:
        lines = open(f, encoding='utf-8', errors='replace').read().splitlines()
    except Exception: continue
    for ln in lines:
        try: o = json.loads(ln)
        except Exception: continue
        msg = o.get('message') or {}
        cont = msg.get('content')
        if not isinstance(cont, list): continue
        ts = o.get('timestamp', '')
        for c in cont:
            if c.get('type') != 'tool_use': continue
            inp = c.get('input') or {}
            name = c.get('name')
            text = None; target = None
            if name == 'Bash':
                cmd = inp.get('command', '')
                m = re.search(r'>>\s*(/tmp/track4-agent/(HANDOFF-[\w.-]+))', cmd)
                if m:
                    target = m.group(2); text = cmd
            elif name in ('Write', 'Edit'):
                p = inp.get('file_path', '')
                m = re.search(r'/tmp/track4-agent/(HANDOFF-[\w.-]+)', p)
                if m:
                    target = m.group(1)
                    text = inp.get('content') or inp.get('new_string') or ''
                    text = f'[{name}]\n' + text
            if target:
                hits.setdefault(target, []).append((ts, os.path.basename(f), text))
for t, lst in hits.items():
    lst.sort()
    with open(os.path.join(out, t), 'w') as fo:
        for ts, fn, text in lst:
            fo.write(f'\n===== {ts} {fn} =====\n{text}\n')
    print(t, len(lst))
