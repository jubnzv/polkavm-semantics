import re, sys, os, subprocess, collections, html, bisect

R = 'b7044addaf48a09f235531f6188c5e7418bed410'
T = 'v0.8.1'
SP = {'pvm.tex'}
GU = 'https://github.com/gavofyork/graypaper/blob/' + R + '/text/'
VU = 'https://github.com/jubnzv/polkavm-semantics/blob/'
GT = 'https://github.com/gavofyork/graypaper/tree/' + R
VT = 'https://github.com/jubnzv/polkavm-semantics/tree/'
DM = ('equation', 'equation*', 'align', 'align*', 'gather', 'gather*', 'multline', 'flalign')
LS = ('itemize', 'enumerate', 'description')
TB = ('longtable', 'tabular')
TR = ('center', 'abstract', 'multicols', 'flushleft')
CONTENT = ('p', 'eq', 'item', 'row')
A = re.compile(r'GP ([a-z_]+\.tex):(\d+)(?:-(\d+))?')
RU = re.compile(r'\s*(\\(mrule|toprule|midrule|bottomrule|hline|endhead|endfirsthead|endfoot)\b|\\cmidrule)')
RE = re.compile(r'\\\\\s*(\[[^\]]*\])?\s*(\\(mrule|bottomrule|midrule|hline)\b|\\cmidrule\([a-z]*\)\{[\d-]+\}|\s)*$')
DF = re.compile(r'\s*\\(newcommand|renewcommand|providecommand|def|let|DeclareMathOperator|undef)\b')
HD = re.compile(r'\s*\\(section|subsection|subsubsection|paragraph)\b')
RD = {'unlikely': None, 'countSetBits64': 102, 'countSetBits32': 103, 'leadingZeroBits64': 104,
      'leadingZeroBits32': 105, 'trailingZeroBits64': 106, 'trailingZeroBits32': 107, 'signExtend8': 108,
      'signExtend16': 109, 'zeroExtend16': 110, 'reverseBytes': 111}


def sh(*a):
    return subprocess.run(a, capture_output=True, text=True, check=True).stdout


def cam(s):
    w = s.split('_')
    return w[0] + ''.join(x[:1].upper() + x[1:] for x in w[1:])


def files(g):
    m = re.findall(r'\\input\{text/([a-z_]+)\.tex\}', sh('git', '-C', g, 'show', R + ':graypaper.tex'))
    return [f + '.tex' for f in m], {f + '.tex': sh('git', '-C', g, 'show', f'{R}:text/{f}.tex') for f in m}


def env(l):
    m = re.match(r'\s*\\begin\{([A-Za-z]+\*?)\}', l)
    return m and m.group(1)


def close(L, i, e):
    d = 0
    q = re.escape(e)
    for j in range(i, len(L)):
        d += len(re.findall(r'\\begin\{%s\}' % q, L[j])) - len(re.findall(r'\\end\{%s\}' % q, L[j]))
        if d <= 0:
            return j
    raise ValueError(f'unclosed {e} at line {i + 1}')


def bal(t):
    t = re.sub(r'\\[{}$]', '', re.sub(r'(?<!\\)%.*', '', t))
    return (t.count('{') == t.count('}') and t.count('$') % 2 == 0
            and len(re.findall(r'\\begin\{', t)) == len(re.findall(r'\\end\{', t)))


def mnem(t):
    m = re.search(r'\\(?:token|texttt)\{([^}]*)\}', t)
    return m and m.group(1).replace('\\_', '_')


def seg(t):
    L = t.removesuffix('\n').split('\n')
    B = []
    i = 0
    blank = lambda l: not l.strip()
    com = lambda l: re.match(r'\s*%', l)

    def start(l):
        return (blank(l) or com(l) or DF.match(l) or HD.match(l) or RU.match(l) or env(l) in DM + LS + TB + TR
                or (l.strip().startswith('\\end{') and l.strip()[5:-1] in TR))

    def table(i, j, e):
        h = next((a for a in range(i, j) if re.search(r'\\endhead|\\endfirsthead', L[a])), None)
        B.append((i + 1, (h if h is not None else i) + 1, 'thead', e))
        a = (h if h is not None else i) + 1
        while a < j:
            if blank(L[a]):
                a += 1
                continue
            if com(L[a]):
                b = a
                while b + 1 < j and com(L[b + 1]):
                    b += 1
                B.append((a + 1, b + 1, 'com', ''))
                a = b + 1
                continue
            if RU.match(L[a]):
                b = a
                while b + 1 < j and RU.match(L[b + 1]):
                    b += 1
                if B[-1][2] == 'row' and B[-1][1] == a:
                    B[-1] = (B[-1][0], b + 1, 'row', B[-1][3])
                else:
                    B.append((a + 1, b + 1, 'rule', ''))
                a = b + 1
                continue
            b = a
            while not (bal('\n'.join(L[a:b + 1])) and RE.search(L[b])) and b < j - 1:
                b += 1
            w = '\n'.join(L[a:b + 1])
            o = re.match(r'\s*(\d+)\s*&', w)
            B.append((a + 1, b + 1, 'row', ((o.group(1) + ' ') if o else '') + (mnem(w) or '')))
            a = b + 1
        B.append((j + 1, j + 1, 'tfoot', e))

    while i < len(L):
        l = L[i]
        e = env(l)
        if blank(l):
            i += 1
        elif com(l):
            j = i
            while j + 1 < len(L) and com(L[j + 1]):
                j += 1
            B.append((i + 1, j + 1, 'com', ''))
            i = j + 1
        elif DF.match(l):
            j = i
            while not bal('\n'.join(L[i:j + 1])) and j + 1 < len(L):
                j += 1
            B.append((i + 1, j + 1, 'def', ''))
            i = j + 1
        elif HD.match(l):
            B.append((i + 1, i + 1, 'h', l.strip()))
            i += 1
        elif RU.match(l):
            B.append((i + 1, i + 1, 'rule', ''))
            i += 1
        elif e in DM:
            j = close(L, i, e)
            x = re.search(r'\\label\{([^}]*)\}', '\n'.join(L[i:j + 1]))
            B.append((i + 1, j + 1, 'eq', x.group(1) if x else ''))
            i = j + 1
        elif e in LS:
            j = close(L, i, e)
            B.append((i + 1, i + 1, 'lopen', e))
            d = 0
            k = []
            for a in range(i + 1, j):
                if d == 0 and re.match(r'\s*\\item\b', L[a]):
                    k.append(a)
                d += len(re.findall(r'\\begin\{(?:%s)\}' % '|'.join(LS), L[a]))
                d -= len(re.findall(r'\\end\{(?:%s)\}' % '|'.join(LS), L[a]))
            if k and k[0] > i + 1:
                B.append((i + 2, k[0], 'p', ''))
            for a, b in zip(k, k[1:] + [j]):
                while b - 1 > a and blank(L[b - 1]):
                    b -= 1
                B.append((a + 1, b, 'item', e))
            B.append((j + 1, j + 1, 'lclose', e))
            i = j + 1
        elif e in TB:
            j = close(L, i, e)
            table(i, j, e)
            i = j + 1
        elif e in TR or (l.strip().startswith('\\end{') and l.strip()[5:-1] in TR):
            B.append((i + 1, i + 1, 'struct', l.strip()))
            i += 1
        else:
            j = i + 1
            while j < len(L) and not start(L[j]):
                j += 1
            B.append((i + 1, j, 'p', ''))
            i = j
    return B, L


def decls(p):
    N = {}
    for l in open(p):
        w = l.rstrip('\n').split('\t')
        if len(w) >= 5 and w[0].startswith('Pvm.'):
            N[w[0][4:]] = (w[1].replace('.', '/') + '.lean', int(w[2]), int(w[3]), w[4])
    return N


def lean(N):
    S, F = ['Pvm'] + [v[0][:-5].replace('/', '.') for v in N.values()], {}
    while S:
        p = S.pop().replace('.', '/') + '.lean'
        if p not in F:
            F[p] = open(p).read().removesuffix('\n').split('\n')
            for l in F[p]:
                m = re.match(r'\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(.*)', l)
                if m:
                    S += [w for w in m.group(1).split('--')[0].split() if w.split('.')[0] == 'Pvm']
    return dict(sorted(F.items()))


def comments(L):
    C = []
    i = 0
    while i < len(L):
        m = re.search(r'/-[-!]?', L[i])
        if m and '--' not in L[i][:m.start()]:
            j = i
            while '-/' not in L[j][m.end() if j == i else 0:]:
                j += 1
            C.append((i + 1, j + 1, L[i][m.start():m.end()]))
            i = j + 1
        else:
            i += 1
    return C


def owner(N, p, l):
    c = [(n, v) for n, v in N.items() if v[0] == p and v[1] <= l <= v[2] and v[3] != 'ctor']
    return min(c, key=lambda x: x[1][2] - x[1][1]) if c else None


def ind(l):
    return len(l) - len(l.lstrip())


def anchors(N, F):
    Q = []
    for p, L in F.items():
        C = comments(L)
        for k, l in enumerate(L, 1):
            for m in A.finditer(l):
                c = next((x for x in C if x[0] <= k <= x[1]), None)
                o = owner(N, p, k)
                n, t = (o[0], o[1][3]) if o else (p[4:-5].replace('/', '.'), 'module')
                if c and c[2] == '/--':
                    if o and c[0] > o[1][1]:
                        s, e = c[0], c[1] + 1
                        while e < len(L) and L[e].strip() and ind(L[e]) > ind(L[c[1]]):
                            e += 1
                        f = re.match(r'\s*\|?\s*([\w.]+)', L[c[1]] if c[1] < len(L) else '')
                        n, t = o[0] + ('.' + f.group(1) if f else ''), 'field'
                    elif o:
                        s, e = o[1][1], o[1][2]
                    else:
                        s, e = c[0], c[1]
                        while e < len(L) and L[e].strip():
                            e += 1
                        n, t = (L[c[1]].strip() if c[1] < len(L) else '')[:70], 'decl'
                    kd = 'decl'
                elif c:
                    s, e, kd = c[0], c[1], 'note'
                elif l[:m.start()].strip().startswith('--'):
                    s = e = k
                    while e < len(L) and L[e].strip() and not (o and e >= o[1][2]):
                        e += 1
                    kd = 'part'
                else:
                    s = e = k
                    while s > 1 and L[s - 2].lstrip().startswith('|') and '=>' not in L[s - 2] and L[k - 1].lstrip().startswith('|'):
                        s -= 1
                    if L[k - 1].lstrip().startswith('|'):
                        while e < len(L) and '=>' not in L[e - 1]:
                            e += 1
                    while e < len(L) and L[e].strip() and ind(L[e]) > ind(L[s - 1]) and not L[e].lstrip().startswith('|'):
                        e += 1
                    kd = 'arm'
                Q.append(dict(f=m.group(1), a=int(m.group(2)), b=int(m.group(3) or m.group(2)), p=p, k=k, s=s, e=e,
                              kind=kd, n=n, t=t, c=(c[0], c[1]) if c else (k, k)))
    return Q


def arms(L, s, e):
    o = []
    cur = []
    for i in range(s, e + 1):
        x = L[i - 1]
        if x.lstrip().startswith('|'):
            cur.append(i)
        if '=>' in x and cur:
            o.append((cur[0], i, ' '.join(L[j - 1].split('=>')[0] for j in cur)))
            cur = []
    return o


def check(O, X, N, F, Q):
    E = []
    for f, (B, L) in X.items():
        own = {}
        for a, b, k, d in B:
            for q in range(a, b + 1):
                if q in own:
                    E.append(f'{f}:{q}: in two blocks')
                own[q] = 1
        for q in range(1, len(L) + 1):
            if L[q - 1].strip() and q not in own:
                E.append(f'{f}:{q}: GP line in no block')
    LB = {}
    for f, (B, L) in X.items():
        for i, l in enumerate(L, 1):
            for m in re.finditer(r'\\label\{([^}]*)\}', l):
                LB[m.group(1)] = (f, i)
    W = 'write `GP <file>.tex:<line>[-<line>]`'
    for p, L in F.items():
        t = '\n'.join(L)
        ln = lambda i: f'{p}:{t.count(chr(10), 0, i) + 1}'
        for m in re.finditer(r'~\d', t):
            E.append(f'{ln(m.start())}: imprecise `~N` reference; {W}')
        for m in re.finditer(r'\bGP\s+(\S+)', t):
            a = A.match(t, m.start())
            if (a is None and re.search(r'\.tex|:\d|^§', m.group(1))) or (a and re.match(r'[–—−]|:\d', t[a.end():])):
                E.append(f'{ln(m.start())}: malformed GP reference `{m.group(0)}`; {W}')
        for m in re.finditer(r'\b(?:GP|Graypaper)\b\s+(?:App\b|Appendix|§|eqs?\.|equation|[Ss]ection)', t):
            E.append(f'{ln(m.start())}: imprecise GP reference `{m.group(0)}`; {W}')
        for m in re.finditer(r'(?<![\w`])[a-z_]+\.tex:\d', t):
            if t[max(0, m.start() - 3):m.start()] != 'GP ':
                E.append(f'{ln(m.start())}: GP line reference without the `GP ` prefix: `{m.group(0)}`')
        pr = set()
        for m in re.finditer(r'`?((?:eq|sec):[A-Za-z0-9]+)`?\s*,\s*' + A.pattern, t):
            pr.add(m.start(1))
        for m in [*re.finditer(r'`?((?:eq|sec):[A-Za-z0-9]+)`?\s*,\s*' + A.pattern, t),
                  *re.finditer(A.pattern + r'\s*,\s*`?((?:eq|sec):[A-Za-z0-9]+)`?(?!\s*,\s*GP )', t)]:
            g = m.groups()
            lb, f, a, b = (g[0], g[1], g[2], g[3]) if g[0].startswith(('eq:', 'sec:')) else (g[3], g[0], g[1], g[2])
            if not g[0].startswith(('eq:', 'sec:')) and m.start(4) in pr:
                continue
            a, b = int(a), int(b or a)
            if lb in LB and not (LB[lb][0] == f and a <= LB[lb][1] <= b):
                E.append(f'{ln(m.start())}: `{lb}` is at GP {LB[lb][0]}:{LB[lb][1]}, outside `GP {f}:{a}-{b}` written next to it')
    for q in Q:
        w = f"{q['p']}:{q['k']}: GP {q['f']}:{q['a']}-{q['b']}"
        if q['f'] not in X:
            E.append(f'{w}: no such GP file')
            continue
        B, L = X[q['f']]
        if not (1 <= q['a'] <= q['b'] <= len(L)):
            E.append(f'{w}: ' + ('range runs backwards' if q['a'] > q['b'] else f'outside the file ({len(L)} lines)'))
            continue
        if not ((q['a'] in {x[0] for x in B} and q['b'] in {x[1] for x in B})
                or any(x[0] <= q['a'] <= q['b'] <= x[1] for x in B)):
            E.append(f'{w}: does not align with GP blocks')
        if not any(L[i - 1].strip() for i in range(q['a'], q['b'] + 1)):
            E.append(f'{w}: blank GP lines')
    G = collections.defaultdict(list)
    for q in Q:
        G[(q['p'],) + q['c']].append(q)
    for (p, s, e), qs in G.items():
        for lb in set(re.findall(r'\b((?:eq|sec):[A-Za-z0-9]+)', '\n'.join(F[p][s - 1:e]))):
            if lb not in LB:
                E.append(f'{p}:{s}: `{lb}` is not a GP label')
            elif not any(q['f'] == LB[lb][0] and q['a'] <= LB[lb][1] <= q['b'] for q in qs):
                E.append(f'{p}:{s}: `{lb}` is at GP {LB[lb][0]}:{LB[lb][1]}, outside every anchor of this comment')
    B, L = X['pvm.tex']
    IR = {}
    GR = []
    for a, b, k, d in B:
        if k == 'row':
            w = d.split()
            if w[0].isdigit():
                IR[cam(w[-1])] = (a, b, int(w[0]))
            else:
                GR.append((a, b, cam(w[-1])))
    C = {n.split('.')[-1] for n, v in N.items() if n.startswith('Instr.') and v[3] == 'ctor'}
    if set(IR) != C:
        E.append(f'instruction rows vs Instr: GP only {sorted(set(IR) - C)}, Lean only {sorted(C - set(IR))}')
    if {c for _, _, c in GR} != C or len(GR) != len(C):
        E.append(f'gas rows vs Instr: GP only {sorted({c for _, _, c in GR} - C)}, Lean only {sorted(C - {c for _, _, c in GR})}')
    at = collections.defaultdict(list)
    for q in Q:
        at[(q['p'], q['k'])].append(q)
    inr = lambda q, r: q['f'] == 'pvm.tex' and r[0] <= q['a'] and q['b'] <= r[1]
    p, s, e, _ = N['Spec.exec']
    fn = {}
    for i in range(s, e + 1):
        m = re.match(r'\s*\|\s*\.(\w+).*?=>.*?\b(exec[A-Z]\w*)', F[p][i - 1])
        if m:
            fn[m.group(1)] = m.group(2)
    for c in sorted(C):
        if c not in fn:
            E.append(f'Spec.exec: no exec function for `.{c}`')
            continue
        qs = [q for q in Q if q['n'] == 'Spec.' + fn[c] and q['kind'] == 'decl']
        if c in IR and (len(qs) != 1 or not inr(qs[0], IR[c])):
            E.append(f'Spec.{fn[c]}: needs exactly one anchor, to its row GP pvm.tex:{IR[c][0]}-{IR[c][1]}; has {[(q["a"], q["b"]) for q in qs]}')
    SH = sorted(a for a, b, k, d in B if k == 'h' and d.startswith('\\subsubsection{Instruction'))
    GH = collections.defaultdict(list)
    for q in Q:
        if q['p'] == 'Pvm/Spec/Operands.lean' and q['kind'] == 'decl' and re.fullmatch(r'Spec\.g[0-9A-Z]+', q['n']):
            GH[q['a']].append(q['n'][5:])
    for h in sorted(set(SH) | set(GH)):
        if h not in SH or len(GH[h]) != 1:
            E.append(f'GP pvm.tex:{h}: operand-group heading anchored by group functions {GH[h]}, needs exactly one')
    grp = lambda c: GH[max([h for h in SH if h < IR[c][0]], default=0)][:1]
    for d, rx, chk in (('Revive.op', r'\s*\|\s*(\d+)\s*=>\s*(\w+)\s+\.(\w+)\s*(--.*)?$', True),
                       ('L64.op', r'\s*\|\s*(\d+)\s*=>\s*\(\d+,\s*(\w+)\s+\.(\w+)\)\s*(--.*)?$', False)):
        p, s, e, _ = N[d]
        ops = collections.defaultdict(list)
        for i in range(s, e + 1):
            l = F[p][i - 1]
            m = re.match(rx, l)
            if not m:
                if l.lstrip().startswith('|') and not re.match(r'\s*\|\s*_\s*=>\s*(\(0,\s*)?none\)?\s*$', l):
                    E.append(f'{p}:{i}: `{d}` arm not of the form `| <opcode> => <group> .<mnemonic>`')
                continue
            o, g, c = int(m.group(1)), m.group(2), m.group(3)
            qs = at[(p, i)]
            if c not in IR or len(qs) != 1 or not inr(qs[0], IR[c]):
                E.append(f'{p}:{i}: `{d}` arm `.{c}` needs exactly one anchor, to its GP row')
            elif [g] != grp(c):
                E.append(f'{p}:{i}: `{d}` arm `.{c}` decodes with `{g}`; its GP row is under the {grp(c)} heading')
            ops[c].append(o)
        if chk:
            for c, v in ops.items():
                if len(v) > 1:
                    E.append(f'Revive.op: `.{c}` at opcodes {v}; GP gives each mnemonic one opcode')
            df = {c: ops[c][0] if ops.get(c) else None for c in IR if (ops[c][0] if ops.get(c) else None) != IR[c][2]}
            if df != RD:
                E.append(f'Revive.op opcodes differ from GP in {df}, expected exactly {RD}')
    p, s, e, _ = N['Spec.row']
    hit = collections.Counter()
    for a, b, t in arms(F[p], s, e):
        cs = set(re.findall(r'\.(\w+)', t))
        qs = [q for i in range(a, b + 1) for q in at[(p, i)]]
        rs = {r[2] for r in GR for q in qs if q['a'] <= r[0] and r[1] <= q['b']}
        for r in GR:
            if any(q['a'] <= r[0] and r[1] <= q['b'] for q in qs):
                hit[r] += 1
        if rs != cs:
            E.append(f'{p}:{b}: `Spec.row` arm {sorted(cs)} anchored to GP rows {sorted(rs)}')
    for r in GR:
        if hit[r] != 1:
            E.append(f'GP pvm.tex:{r[0]}-{r[1]} (`{r[2]}` cost row): anchored by {hit[r]} `Spec.row` arms, needs 1')
    rd = open('README.md').read()
    if R[:7] not in rd or T not in rd:
        E.append(f'README.md must name the GP pin {T} ({R[:7]})')
    return E


def coverage(X, Q):
    V = {}
    for f, (B, L) in X.items():
        qs = [q for q in Q if q['f'] == f]
        c = [x for x in B if x[2] in CONTENT]
        h = [x for x in c if any(q['a'] <= x[1] and x[0] <= q['b'] for q in qs)]
        V[f] = (len(c), len(h), len(qs))
    return V


K = re.compile(r'\\[A-Za-z¬@]+|\\.|#\d|%[^\n]*\n?|\s+|.', re.S)
CS = re.compile(r'\\[A-Za-z¬@]+$')
NW = {'\\left', '\\right', '\\middle', '\\big', '\\Big', '\\bigg', '\\Bigg', '\\bigl', '\\bigr', '\\Bigl', '\\Bigr',
      '\\biggl', '\\biggr', '\\begin', '\\end'}
SHIM = {
    '\\Jam': '\\text{Jam}', '\\eg': 'e.g.', '\\Eg': 'E.g.', '\\ie': 'i.e.', '\\Ie': 'I.e.', '\\etc': '\\&c.',
    '\\nb': '\\textsc{nb}', '\\fault': '\\unicode{x2132}', '\\doubleplus': '\\mathbin{+\\!\\!+}',
    '\\orderedin': '\\mathrel{\\lessdot}', '\\tricolon': '\\mathrel{\\unicode{x2AF6}}',
}


def tok(s):
    return [t for t in K.findall(s) if t[0] != '%']


def ws(T, i):
    while i < len(T) and T[i].isspace():
        i += 1
    return i


def grp(T, i):
    d = 0
    for j in range(i, len(T)):
        if T[j] == '{':
            d += 1
        elif T[j] == '}':
            d -= 1
            if d == 0:
                return T[i + 1:j], j + 1
    return T[i + 1:], len(T)


def opt(T, i):
    d = 0
    for j in range(i + 1, len(T)):
        if T[j] == '{':
            d += 1
        elif T[j] == '}':
            d -= 1
        elif T[j] == ']' and d == 0:
            return T[i + 1:j], j + 1
    return T[i + 1:], len(T)


def define(T, D):
    i = 0
    while i < len(T):
        t = T[i]
        try:
            if t in ('\\newcommand', '\\renewcommand', '\\providecommand'):
                j = ws(T, i + 1)
                if T[j] == '*':
                    j = ws(T, j + 1)
                if T[j] == '{':
                    m, j = grp(T, j)
                    m = [x for x in m if not x.isspace()][0]
                else:
                    m, j = T[j], j + 1
                j = ws(T, j)
                n, f = 0, None
                if j < len(T) and T[j] == '[':
                    a, j = opt(T, j)
                    n = int(''.join(a))
                    j = ws(T, j)
                if j < len(T) and T[j] == '[':
                    f, j = opt(T, j)
                    j = ws(T, j)
                b, j = grp(T, j) if T[j] == '{' else ([T[j]], j + 1)
                if not (t == '\\providecommand' and m in D) and m not in SHIM and m not in ('\\left', '\\right'):
                    D[m] = (n, f, b)
                i = j
                continue
            if t == '\\DeclareMathOperator':
                j = ws(T, i + 1)
                if T[j] == '*':
                    j = ws(T, j + 1)
                m, j = grp(T, j)
                j = ws(T, j)
                b, j = grp(T, j)
                D[[x for x in m if not x.isspace()][0]] = (0, None, ['\\operatorname', '{'] + b + ['}'])
                i = j
                continue
            if t == '\\def':
                j = ws(T, i + 1)
                m = T[j]
                j += 1
                q = []
                while T[j] != '{':
                    q.append(T[j])
                    j += 1
                b, j = grp(T, j)
                if all(re.fullmatch(r'#\d', x) for x in q) and m not in SHIM:
                    D[m] = (len(q), None, b)
                i = j
                continue
            if t == '\\let':
                j = ws(T, i + 1)
                m = T[j]
                j = ws(T, j + 1)
                if T[j] == '=':
                    j = ws(T, j + 1)
                if m not in ('\\left', '\\right'):
                    D[m] = (0, None, ['\x00' + T[j]] if T[j] not in D else D[T[j]][2])
                i = j + 1
                continue
            if t == '\\undef':
                b, j = grp(T, ws(T, i + 1))
                for x in b:
                    D.pop(x, None)
                i = j
                continue
        except (IndexError, ValueError):
            pass
        i += 1


CW = re.compile(r'\\[A-Za-z@]+')


def expand(T, D):
    s = list(reversed(T))
    o = []
    k = 0

    def sk():
        while s and s[-1].isspace():
            s.pop()

    def g():
        s.pop()
        d = 1
        r = []
        while s:
            x = s.pop()
            if x == '{':
                d += 1
            elif x == '}':
                d -= 1
                if d == 0:
                    return r
            r.append(x)
        return r

    def a():
        sk()
        if not s:
            return []
        return g() if s[-1] == '{' else [s.pop()]

    def oa():
        sk()
        if not (s and s[-1] == '['):
            return None
        s.pop()
        d = 0
        r = []
        while s:
            x = s.pop()
            if x == '{':
                d += 1
            elif x == '}':
                d -= 1
            elif x == ']' and d == 0:
                return r
            r.append(x)
        return r

    while s:
        t = s.pop()
        if t[0] == '\x00':
            if o and CW.fullmatch(o[-1]) and t[1:2].isalpha():
                o.append(' ')
            o.append(t[1:])
            continue
        if t in SHIM:
            s.extend(reversed(tok(SHIM[t])))
            continue
        if t in D:
            k += 1
            if k > 200000:
                raise RuntimeError('macro loop')
            n, f, b = D[t]
            v = []
            if f is not None:
                x = oa()
                v.append(f if x is None else x)
                n -= 1
            for _ in range(n):
                v.append(a())
            r = []
            for x in b:
                r += v[int(x[1]) - 1] if re.fullmatch(r'#\d', x) and int(x[1]) <= len(v) else (['\x00' + x] if x == t else [x])
            p = next((x for x in reversed(o) if not x.isspace()), None)
            if '\\middle' not in r and (p in ('^', '_') or (p and CS.match(p) and p not in NW)):
                r = ['{'] + r + ['}']
            s.extend(reversed(r))
            continue
        if o and CW.fullmatch(o[-1]) and t[:1].isalpha():
            o.append(' ')
        o.append(t)
    return ''.join(o)


def brace(s, i):
    d = 0
    j = i
    while j < len(s):
        c = s[j]
        if c == '\\':
            j += 2
            continue
        if c == '{':
            d += 1
        elif c == '}':
            d -= 1
            if d == 0:
                return s[i + 1:j], j + 1
        j += 1
    return s[i + 1:], len(s)


def bracket(s, i):
    d = 0
    j = i + 1
    while j < len(s):
        c = s[j]
        if c == '\\':
            j += 2
            continue
        if c == '{':
            d += 1
        elif c == '}':
            d -= 1
        elif c == ']' and d == 0:
            return s[i + 1:j], j + 1
        j += 1
    return s[i + 1:], len(s)


def arg(s, i):
    while i < len(s) and s[i] in ' \t\n':
        i += 1
    if i < len(s) and s[i] == '{':
        return brace(s, i)
    m = re.match(r'\\[A-Za-z]+|\\.|.', s[i:], re.S)
    return (m.group(0), i + len(m.group(0))) if m else ('', i)


def envend(s, i, e):
    q = re.escape(e)
    d = 0
    for m in re.finditer(r'\\(begin|end)\{%s\}' % q, s[i:]):
        d += 1 if m.group(1) == 'begin' else -1
        if d == 0:
            return i + m.start(), i + m.end()
    return len(s), len(s)


def unbox(s):
    for n, pre in (('scalebox', 1), ('raisebox', 1), ('rotatebox', 1), ('resizebox', 2), ('vcenter', 0), ('ensuremath', 0), ('multicolumn', 2)):
        while True:
            m = re.search(r'\\%s(?![A-Za-z])' % n, s)
            if not m:
                break
            j = m.end()
            for _ in range(pre):
                _, j = arg(s, j)
                while j < len(s) and s[j] == '[':
                    _, j = bracket(s, j)
            while j < len(s) and s[j] == '[':
                _, j = bracket(s, j)
            x, j = arg(s, j)
            s = s[:m.start()] + '{' + x + '}' + s[j:]
    s = re.sub(r'\\hbox\s*(to\s*[\d.]+\w+)?\s*\{', r'\\text{', s)
    s = re.sub(r'\\(offinterlineskip|xspace|@|small|footnotesize|scriptsize|normalsize|protect|relax|nonumber|notag|span)(?![A-Za-z])', '', s)
    s = re.sub(r'\\vskip\s*-?[\d.]+\s*\w+', '', s)
    s = re.sub(r'\\label\{[^}]*\}', '', s)
    s = re.sub(r'\\left\s*\\lsem(?![A-Za-z])', r'\\mathopen{\\lsem}', s)
    s = re.sub(r'\\right\s*\\rsem(?![A-Za-z])', r'\\mathclose{\\rsem}', s)
    s = re.sub(r'\\left\s*\\langlebar(?![A-Za-z])', r'\\left\\langle\\!\\!\\left\\vert ', s)
    s = re.sub(r'\\right\s*\\ranglebar(?![A-Za-z])', r'\\right\\vert\\!\\!\\right\\rangle ', s)
    s = re.sub(r'\\middle\s*\\lwavy(?![A-Za-z])', r'\\mathrel{\\unicode{x2307}}', s)
    s = re.sub(r'\\middle\s*\\lWavy(?![A-Za-z])', r'\\mathrel{\\unicode{x2307}\\!\\unicode{x2307}}', s)
    s = re.sub(r'\\mathbb\{([a-z])\}', lambda m: chr(0x1D552 + ord(m.group(1)) - 97), s)
    s = re.sub(r'\\mathbb\{([0-9])\}', lambda m: chr(0x1D7D8 + ord(m.group(1)) - 48), s)
    s = s.replace('\\textsc{', '\\text{').replace('\\textsf{', '\\textsf{')
    return s


def cmt(raw):
    o = []
    for l in raw.split('\n'):
        i = 0
        while i < len(l):
            if l[i] == '\\':
                i += 2
            elif l[i] == '%':
                o.append(l[i:])
                break
            else:
                i += 1
    return o


def mref(m):
    t, x = LBL.get(m.group(1)), m.group(1).replace('_', '\\_')
    return ('\\href{%s}{\\textrm{%s}}' % (t, x)) if t else '\\textrm{%s}' % x


def math(s, d=False):
    s = re.sub(r'\\(?:eq|auto|c|C)?ref\{([^}]*)\}', mref, unbox(s)).strip()
    if (len(s) - len(s.rstrip('\\'))) % 2:
        s += ' '
    e = html.escape(s, quote=False)
    if d:
        return '<div class="dm">' + (e if s.startswith('\\begin') else '\\[' + e + '\\]') + '</div>'
    return '<span class="im">\\(' + e + '\\)</span>'


TXT = {'emph': ('<em>', '</em>'), 'textit': ('<em>', '</em>'), 'textbf': ('<b>', '</b>'), 'textsc': ('<span class="sc">', '</span>'),
       'texttt': ('<code>', '</code>'), 'textsf': ('<span class="sf">', '</span>'), 'textrm': ('', ''), 'text': ('', ''),
       'mbox': ('', ''), 'textnormal': ('', ''), 'underline': ('<u>', '</u>'), 'textup': ('', ''), 'thead': ('<b>', '</b>'),
       'textsuperscript': ('<sup>', '</sup>'), 'paragraph': ('<b>', '</b> ')}
SYM = {'S': '§', 'ldots': '…', 'dots': '…', 'cdots': '⋯', 'textendash': '–', 'textemdash': '—', '&': '&amp;', '%': '%',
       '$': '$', '#': '#', '_': '_', '{': '{', '}': '}', ',': '&#8201;', ';': ' ', ' ': ' ', ':': ' ', '!': '',
       'textbackslash': '\\', 'copyright': '©', 'LaTeX': 'LaTeX', 'TeX': 'TeX', 'dag': '†', 'newline': '<br>',
       'par': '<br>', 'quad': '&emsp;', 'qquad': '&emsp;&emsp;', 'enspace': '&ensp;', 'hfill': ' ', '-': '', '/': '',
       "'": '', '"': '', '`': '', '^': '^', '~': '~', 'slash': '/', 'textasciitilde': '~'}
DROP = {'xspace', '@', 'small', 'footnotesize', 'scriptsize', 'normalsize', 'large', 'Large', 'LARGE', 'noindent',
        'centering', 'raggedright', 'medskip', 'bigskip', 'smallskip', 'clearpage', 'newpage', 'protect', 'relax',
        'vfill', 'displaystyle', 'bf', 'it', 'em', 'rm', 'sf', 'tt', 'maketitle', 'columnbreak', 'balance', 'linebreak',
        'pagebreak', 'nopagebreak', 'allowbreak', 'sloppy', 'hspace', 'vspace', 'phantom', 'label', 'index',
        'aboverulesep', 'belowrulesep', 'mrule', 'toprule', 'midrule', 'bottomrule', 'hline', 'endhead', 'cmidrule'}
DROPARG = {'hspace': 1, 'vspace': 1, 'phantom': 1, 'label': 1, 'index': 1}
UNK = collections.Counter()


def tex(s, ctx):
    o = []
    i = 0
    n = len(s)
    while i < n:
        c = s[i]
        if c == '$':
            dd = s.startswith('$$', i)
            j = i + (2 if dd else 1)
            d = 0
            while j < n:
                if s[j] == '\\':
                    j += 2
                    continue
                if s[j] == '{':
                    d += 1
                elif s[j] == '}':
                    d -= 1
                elif s[j] == '$' and d <= 0:
                    break
                j += 1
            o.append(math(s[i + (2 if dd else 1):j], dd))
            i = j + (2 if dd else 1)
        elif s.startswith('\\(', i) or s.startswith('\\[', i):
            cl = '\\)' if s[i + 1] == '(' else '\\]'
            j = s.find(cl, i + 2)
            j = n if j < 0 else j
            o.append(math(s[i + 2:j], cl == '\\]'))
            i = j + 2
        elif c == '\\':
            m = re.match(r'\\([A-Za-z@]+)(\*?)|\\(.)', s[i:], re.S)
            if not m:
                o.append('\\')
                i += 1
                continue
            name = m.group(1) or m.group(3)
            i += len(m.group(0))
            if name == '\\':
                if i < n and s[i] == '[':
                    _, i = bracket(s, i)
                o.append('<br>')
            elif name == 'begin':
                e, i = brace(s, i)
                a, b = envend(s, i, e)
                body = s[i:a]
                i = b
                if e in DM:
                    o.append(math('\\begin{%s}%s\\end{%s}' % (e, body, e), True))
                elif e in LS:
                    o.append(lst(body, e, ctx))
                elif e in TB:
                    o.append(tabular(body, ctx))
                elif e in ('aligned', 'cases', 'array', 'gathered', 'split', 'alignedat', 'rcases'):
                    o.append(math('\\begin{%s}%s\\end{%s}' % (e, body, e)))
                else:
                    o.append(tex(body, ctx))
            elif name == 'end':
                _, i = brace(s, i)
            elif name in TXT:
                x, i = arg(s, i)
                o.append(TXT[name][0] + tex(x, ctx) + TXT[name][1])
            elif name in ('ref', 'eqref', 'autoref', 'cref', 'Cref', 'pageref'):
                x, i = arg(s, i)
                t = ctx['labels'].get(x)
                o.append(f'<a class="ref" href="{url(t[0], bstart(t[0], t[1]))}">{html.escape(x)}</a>' if t else html.escape(x))
            elif name in ('cite', 'autocite', 'textcite', 'citep', 'citet', 'parencite', 'citealp'):
                while i < n and s[i] == '[':
                    _, i = bracket(s, i)
                x, i = arg(s, i)
                o.append('<span class="cite">[' + html.escape(x) + ']</span>')
            elif name == 'footnote':
                x, i = arg(s, i)
                o.append('<span class="fn">[' + tex(x, ctx) + ']</span>')
            elif name == 'url':
                x, i = arg(s, i)
                while x[:1] == '{' and x[-1:] == '}':
                    x = x[1:-1]
                o.append(f'<a href="{html.escape(x)}">{html.escape(x)}</a>')
            elif name == 'href':
                u, i = arg(s, i)
                x, i = arg(s, i)
                while u[:1] == '{' and u[-1:] == '}':
                    u = u[1:-1]
                o.append(f'<a href="{html.escape(u)}">{tex(x, ctx)}</a>')
            elif name == 'oldstylenums':
                x, i = arg(s, i)
                o.append(tex(x, ctx))
            elif name == 'nicefrac':
                x, i = arg(s, i)
                y, i = arg(s, i)
                o.append(tex(x, ctx) + '&frasl;' + tex(y, ctx))
            elif name == 'ensuremath':
                x, i = arg(s, i)
                o.append(math(x))
            elif name in ('makecell',):
                while i < n and s[i] == '[':
                    _, i = bracket(s, i)
                x, i = arg(s, i)
                o.append(tex(x, ctx))
            elif name == 'multicolumn':
                _, i = arg(s, i)
                _, i = arg(s, i)
                x, i = arg(s, i)
                o.append(tex(x, ctx))
            elif name == 'item':
                lb = ''
                if i < n and s[i] == '[':
                    lb, i = bracket(s, i)
                o.append('<br>• ' + (('<b>' + tex(lb, ctx) + '</b> ') if lb else ''))
            elif name in DROP:
                if name in DROPARG:
                    _, i = arg(s, i)
                if name in ('aboverulesep', 'belowrulesep'):
                    mm = re.match(r'\s*=\s*[\d.]+\s*\w+', s[i:])
                    if mm:
                        i += len(mm.group(0))
            elif name in SYM:
                o.append(SYM[name])
            else:
                UNK[name] += 1
                o.append('<span class="unk">\\' + html.escape(name) + '</span>')
        elif c in '{}':
            i += 1
        elif c == '~':
            o.append('&nbsp;')
            i += 1
        elif s.startswith('---', i):
            o.append('—')
            i += 3
        elif s.startswith('--', i):
            o.append('–')
            i += 2
        elif s.startswith('``', i):
            o.append('“')
            i += 2
        elif s.startswith("''", i):
            o.append('”')
            i += 2
        elif c == '\n' and s.startswith('\n\n', i):
            o.append('<br><br>')
            i += 2
        else:
            o.append(html.escape(c))
            i += 1
    return ''.join(o)


def lst(body, e, ctx):
    t = {'itemize': 'ul', 'enumerate': 'ol', 'description': 'ul'}[e]
    parts = re.split(r'\\item\b', body)
    o = []
    for x in parts[1:]:
        lb = ''
        x = x.lstrip()
        if x.startswith('['):
            lb, j = bracket(x, 0)
            x = x[j:]
        o.append('<li>' + (('<b>' + tex(lb, ctx) + '</b> ') if lb else '') + tex(x, ctx) + '</li>')
    return f'<{t} class="l">' + ''.join(o) + f'</{t}>'


def cells(r):
    o = []
    d = 0
    m = False
    j0 = 0
    i = 0
    E = 0
    while i < len(r):
        c = r[i]
        if c == '\\':
            if r.startswith('\\begin{', i):
                E += 1
            elif r.startswith('\\end{', i):
                E -= 1
            i += 2
            continue
        if c == '{':
            d += 1
        elif c == '}':
            d -= 1
        elif c == '$':
            m = not m
        elif c == '&' and d == 0 and not m and E == 0:
            o.append(r[j0:i])
            j0 = i + 1
        i += 1
    o.append(r[j0:])
    return o


def strip_row(r):
    r = re.sub(r'(\\(mrule|bottomrule|midrule|toprule|hline|endhead|endfirsthead)\b|\\cmidrule\([a-z]*\)\{[\d-]+\})', '', r)
    return re.sub(r'\\\\\s*(\[[^\]]*\])?\s*$', '', r.strip())


def rowhtml(r, ctx, th=False):
    o = []
    for x in cells(strip_row(r)):
        sp = 1
        mm = re.match(r'\s*\\multicolumn\{(\d+)\}', x)
        if mm:
            sp = int(mm.group(1))
        o.append(f'<div class="td{" th" if th else ""}" style="grid-column: span {sp}">' + tex(x.strip(), ctx) + '</div>')
    return o


def colspec(l):
    m = re.search(r'\\begin\{(?:longtable|tabular)\}(?:\[[^\]]*\])?\{((?:[^{}]|\{[^{}]*\})*)\}', l)
    if not m:
        return '1fr'
    w = re.findall(r'p\{([\d.]+)(mm|cm)\}|([lcr])', m.group(1))
    r = []
    for a, u, x in w:
        r.append(f'{float(a) * (10 if u == "cm" else 1):g}fr' if a else 'minmax(3em, auto)')
    return ' '.join(r) or '1fr'


def tabular(body, ctx):
    rows = re.split(r'\\\\', body)
    o = []
    for r in rows:
        r = strip_row(r)
        if r.strip():
            o.append('<div class="tr" style="grid-template-columns: repeat(%d, auto)">' % len(cells(r)) + ''.join(rowhtml(r, ctx)) + '</div>')
    return '<div class="tab">' + ''.join(o) + '</div>'


KW = r'\b(def|theorem|lemma|abbrev|structure|inductive|class|instance|where|match|with|fun|let|if|then|else|do|by|have|show|from|at|namespace|end|open|section|variable|private|noncomputable|example|deriving|termination_by|decreasing_by|for|in|return|unless|mut|omit|include|calc|simp|omega|decide|exact|intro|cases|induction|rfl|rw|unfold)\b'


def hl(code):
    o = []
    st = False
    for l in code:
        x = []
        i = 0
        while i < len(l):
            if st:
                j = l.find('-/', i)
                if j < 0:
                    x.append('<span class="c">' + html.escape(l[i:]) + '</span>')
                    i = len(l)
                else:
                    x.append('<span class="c">' + html.escape(l[i:j + 2]) + '</span>')
                    i = j + 2
                    st = False
                continue
            if l.startswith('/-', i):
                st = True
                continue
            if l.startswith('--', i):
                x.append('<span class="c">' + html.escape(l[i:]) + '</span>')
                break
            m = re.match(r'"(?:[^"\\]|\\.)*"', l[i:])
            if m:
                x.append('<span class="st">' + html.escape(m.group(0)) + '</span>')
                i += len(m.group(0))
                continue
            m = re.match(KW, l[i:])
            if m and (i == 0 or not (l[i - 1].isalnum() or l[i - 1] in '._')):
                x.append('<span class="k">' + m.group(0) + '</span>')
                i += len(m.group(0))
                continue
            m = re.match(r'[A-Za-z_][\w.\'!?]*|\d+|.', l[i:])
            x.append(html.escape(m.group(0)))
            i += len(m.group(0))
        o.append(''.join(x))
    return o


LBL = {}
BS = {}
PG = {}


def parts(f, B, L):
    h = [a for a, b, k, d in B if k == 'h' and re.match(r'\s*\\subsection\b', L[a - 1])] if f in SP else []
    o = [(1, '', f[:-4] + '.html')]
    for i, a in enumerate(h):
        x = re.sub(r'\\label\{[^}]*\}', '', L[a - 1])
        x = re.sub(r'\\([&%$#_])', r'\1', arg(x, re.match(r'\s*\\subsection\*?', x).end())[0]).strip()
        o = [(1, x, o[0][2])] if i == 0 else o + [(a, x, f[:-4] + '-' + re.sub(r'[^a-z0-9]+', '-', x.lower()).strip('-') + '.html')]
    return o


def pof(f, a):
    p = PG.get(f, [(1, '', f[:-4] + '.html')])
    return p[bisect.bisect_right([x[0] for x in p], a) - 1][2]


def url(f, a):
    return f'{pof(f, a)}#L{a}'


def bstart(f, a):
    b = BS.get(f, [a])
    return b[max(bisect.bisect_right(b, a) - 1, 0)]


def hilite_anchor(h):
    return re.sub(r'GP ([a-z_]+\.tex):(\d+)(?:-(\d+))?', lambda m: f'<a class="ga" href="{url(m.group(1), bstart(m.group(1), int(m.group(2))))}">{m.group(0)}</a>', h)


CSS = r'''
:root{--bg:#fdfcfa;--fg:#1d1d1f;--mut:#8a8a8e;--line:#e6e3dd;--acc:#2f5fd0;--cov:#2f9e6b;--card:#f4f2ee;--side:#f1efea}
*{box-sizing:border-box}body{margin:0;font:15px/1.5 -apple-system,"Segoe UI",Helvetica,Arial,sans-serif;color:var(--fg);background:var(--bg)}
nav{position:fixed;top:0;left:0;bottom:0;width:210px;overflow:auto;background:var(--side);border-right:1px solid var(--line);padding:12px 0}
nav h1{font-size:13px;margin:0 14px 2px;letter-spacing:.02em}nav .pin{font-size:11px;color:var(--mut);margin:0 14px 10px}
nav a{display:flex;justify-content:space-between;gap:6px;padding:3px 14px;color:var(--fg);text-decoration:none;font-size:13px}
nav a:hover{background:#e7e4dd}nav a.on{background:#dfe6f7;color:var(--acc);font-weight:600}nav a i{flex:none;font-style:normal;color:var(--mut);font-size:11px}
nav a.z{color:var(--mut)}nav .pin a{display:inline;padding:0;font-size:inherit;color:var(--acc)}nav .pin a:hover{background:none;text-decoration:underline}nav a.up{font-weight:600}nav a.sub{padding-left:26px;font-size:12px}main{margin-left:210px}
header .pn{margin-left:auto}header .pn a{margin-left:12px}
header{position:sticky;top:0;z-index:2;background:var(--bg);border-bottom:1px solid var(--line);padding:8px 16px;display:flex;gap:16px;align-items:baseline;flex-wrap:wrap}
header h2{margin:0;font-size:17px}header span{color:var(--mut);font-size:13px}header label{font-size:13px;color:var(--mut)}
.r{display:grid;grid-template-columns:62px minmax(0,1.25fr) minmax(0,1fr);border-bottom:1px solid #f0eee9}
.r>.ln{font:11px/1.9 ui-monospace,Menlo,monospace;color:var(--mut);text-align:right;padding:4px 8px 4px 0;border-left:3px solid transparent;cursor:pointer;user-select:none}
.r.cov>.ln{border-left-color:var(--cov)}.r{scroll-margin-top:var(--hh,60px)}main::after{content:'';display:block;height:75vh}.r:target{background:#fff8dc}.r:target>.ln{color:var(--acc)}
.card{scroll-margin-top:var(--hh,60px)}.card:target{border-color:var(--acc);box-shadow:0 0 0 2px #fff8dc}.card .hd a.pl{opacity:0;font-size:13px;margin-right:-4px}.card:hover .hd a.pl,.card:target .hd a.pl{opacity:1}
.r>.ln .pl{display:block;color:var(--mut);text-decoration:none;font-size:13px;opacity:0}.r:hover>.ln .pl,.r:target>.ln .pl{opacity:1}.r>.ln .pl:hover{color:var(--acc)}.r>.ln:hover{color:var(--acc)}
.gp{padding:4px 14px;min-width:0;overflow-x:auto}.lean{padding:4px 10px;min-width:0;border-left:1px solid var(--line)}
.r.s{display:none}.r.s.show{display:grid}.r.s .gp,.r.s .ln{color:var(--mut)}
.gp h1,.gp h2,.gp h3,.gp h4{margin:.5em 0 .2em}.gp p{margin:.2em 0}
.dm{overflow-x:auto;padding:2px 0}.unk{color:#b0412e;font-family:monospace}.sc{font-variant:small-caps}
.cite{color:var(--mut)}.fn{color:#666;font-size:.9em}code{font-size:.92em}
.tr{display:grid;gap:0 10px;align-items:start}.td{min-width:0;overflow-x:auto}.th{font-weight:600}
.item{padding-left:1.2em;text-indent:-1.2em}.item b.lb{margin-right:.4em}
pre.raw{display:none;margin:4px 0;padding:6px 8px;background:#f6f4ef;border:1px solid var(--line);font:12px/1.45 ui-monospace,Menlo,monospace;white-space:pre-wrap;color:#444}
.r.raw pre.raw{display:block}.com{font:12px ui-monospace,Menlo,monospace;color:#9a6b2f;white-space:pre-wrap}
details.def summary{font:11px ui-monospace,Menlo,monospace;color:var(--mut);cursor:pointer}details.def pre{font:11px/1.4 ui-monospace,Menlo,monospace;color:var(--mut);white-space:pre-wrap;margin:2px 0}
.card{background:var(--card);border:1px solid var(--line);border-radius:6px;margin:4px 0;overflow:hidden}
.card .hd{display:flex;gap:8px;align-items:baseline;flex-wrap:wrap;padding:3px 8px;font-size:12px;border-bottom:1px solid var(--line)}
.card .hd b{font-family:ui-monospace,Menlo,monospace;font-size:12px}.card .hd a{color:var(--mut);text-decoration:none}.card .hd a:hover{color:var(--acc)}
.tag{font-size:10px;text-transform:uppercase;letter-spacing:.05em;padding:0 5px;border-radius:3px;background:#e2dfd8;color:#555}
.tag.thm{background:#dcefe4;color:#1f6b46}.tag.def{background:#dfe6f7;color:#2f4f9e}.tag.arm{background:#f3e6d4;color:#86561c}
pre.code{margin:0;padding:6px 0;font:12px/1.45 ui-monospace,Menlo,monospace;overflow-y:auto;max-height:26em;white-space:pre-wrap}
pre.code .l{display:flex;padding:0 8px 0 0}pre.code .l.a{background:#fff3c4}pre.code .n{flex:none;width:3.2em;text-align:right;margin-right:8px;color:#aaa;user-select:none}
pre.code .ga{white-space:nowrap}pre.code .t{flex:1;min-width:0;overflow-wrap:break-word;padding-left:calc((var(--i) + 4) * 1ch);text-indent:calc((var(--i) + 4) * -1ch)}
.c{color:#6a737d}.k{color:#a3367a}.st{color:#2b7a3b}a.ga{color:var(--acc)}
table.ix{border-collapse:collapse;margin:16px}table.ix td,table.ix th{padding:4px 12px;border-bottom:1px solid var(--line);text-align:left;font-size:14px}
.bar{display:inline-block;height:8px;background:var(--cov);border-radius:2px;vertical-align:middle}
'''

JS = r'''
const nv=document.querySelector('nav'),nk='gpnav',ns=()=>sessionStorage.setItem(nk,nv.scrollTop);nv.scrollTop=+sessionStorage.getItem(nk)||0;
const nc=nv.querySelector('a.on');if(nc){const a=nc.getBoundingClientRect(),b=nv.getBoundingClientRect();if(a.top<b.top||a.bottom>b.bottom)nv.scrollTop+=a.top-b.top-b.height/2}
nv.addEventListener('click',ns);addEventListener('pagehide',ns);
document.querySelectorAll('.r>.ln').forEach(e=>e.addEventListener('click',v=>{if(!v.target.closest('a'))e.parentElement.classList.toggle('raw')}));
const hh=()=>{const h=document.querySelector('header');document.documentElement.style.setProperty('--hh',(h?h.offsetHeight:0)+8+'px')};hh();addEventListener('resize',hh);
const go=()=>{const h=decodeURIComponent(location.hash),m=h.match(/^#L(\d+)(@.+)?$/);if(!m)return;const n=+m[1];
if(typeof GPP!=='undefined'){const p=GPP.filter(x=>x[0]<=n).pop()[1];if(p!==(location.pathname.split('/').pop()||'index.html')){location.replace(p+location.hash);return}}
let e=document.getElementById(h.slice(1));if(!e&&m[2]){location.replace('#L'+n);return}if(!e){const k=[...document.querySelectorAll('.r[id^=L]')].map(x=>+x.id.slice(1)).filter(x=>x<=n);if(!k.length)return;location.replace('#L'+Math.max(...k));return}
const w=e.closest('.r');if(w.classList.contains('s'))w.classList.add('show');e.scrollIntoView()};
go();addEventListener('hashchange',go);let ui=false;['wheel','keydown','touchstart','mousedown'].forEach(x=>addEventListener(x,()=>ui=true,{once:true}));
if(window.MathJax)MathJax.startup={ready:()=>{MathJax.startup.defaultReady();MathJax.startup.promise.then(()=>{if(!ui)go()})}};
const sb=document.getElementById('struct');if(sb)sb.addEventListener('change',()=>document.querySelectorAll('.r.s').forEach(e=>e.classList.toggle('show',sb.checked)));
const ob=document.getElementById('only');if(ob)ob.addEventListener('change',()=>document.querySelectorAll('.r').forEach(e=>{if(!e.classList.contains('cov'))e.style.display=ob.checked?'none':''}));
'''

MJ = r'''<script>window.MathJax={loader:{load:['[tex]/mathtools','[tex]/textmacros','[tex]/unicode','[tex]/boldsymbol']},
tex:{packages:{'[+]':['mathtools','textmacros','unicode','boldsymbol']},tags:'none',
macros:{nicefrac:['\\tfrac{#1}{#2}',2],lightning:'\\unicode{x21AF}',bm:['\\boldsymbol{#1}',1],lsem:'\\unicode{x27E6}',accentset:['\\overset{#1}{#2}',2],wideparen:['\\overparen{#1}',1],Aries:'\\unicode{x2648}',Taurus:'\\unicode{x2649}',Gemini:'\\unicode{x264A}',downspoon:'\\mathbin{\\style{display:inline-block;transform:rotate(90deg)}{\\multimap}}',nwspoon:'\\mathbin{\\style{display:inline-block;transform:rotate(225deg)}{\\multimap}}',sespoon:'\\mathbin{\\style{display:inline-block;transform:rotate(45deg)}{\\multimap}}',rsem:'\\unicode{x27E7}',
mathbbm:['\\mathbb{#1}',1],textsc:['\\text{#1}',1],thead:['\\text{#1}',1]}},
options:{ignoreHtmlClass:'r',processHtmlClass:'im|dm'},chtml:{displayAlign:'left',displayIndent:'1em'}};</script>
<script defer src="https://cdn.jsdelivr.net/npm/mathjax@3.2.2/es5/tex-chtml.js"></script>'''


def card(q, F, N, sha, a):
    L = F[q['p']]
    t = q['t']
    tg = {'thm': ('theorem', 'thm'), 'def': ('def', 'def'), 'ind': ('type', 'def'), 'module': ('note', ''),
          'decl': ('decl', 'def'), 'field': ('field', 'def')}.get(t, (t, ''))
    if q['kind'] == 'arm':
        tg = ('case', 'arm')
    elif q['kind'] in ('part', 'note') and t != 'thm':
        tg = ('note' if q['kind'] == 'note' else 'part', '')
    code = hl(L[q['s'] - 1:q['e']])
    body = ''.join(f'<span class="l{" a" if q["s"] + i in q["ks"] else ""}"><span class="n">{q["s"] + i}</span><span class="t" style="--i:{ind(L[q["s"] + i - 1])}">{hilite_anchor(x)}</span></span>'
                   for i, x in enumerate(code))
    lnk = f'{VU}{sha}/{q["p"]}#L{q["s"]}-L{q["e"]}'
    i = f'L{a}@{q["p"]}:{q["s"]}'
    return (f'<div class="card" id="{i}"><div class="hd"><a class="pl" href="#{i}" title="link to this entry">#</a><span class="tag {tg[1]}">{tg[0]}</span><b>{html.escape(q["n"])}</b>'
            f'<a href="{lnk}">{q["p"]}:{q["s"]}{"" if q["s"] == q["e"] else "-" + str(q["e"])}</a></div>'
            f'<pre class="code">{body}</pre></div>')


def render(O, X, N, F, Q, V, out, sha, dirty):
    os.makedirs(out, exist_ok=True)
    labels = {}
    for f, (B, L) in X.items():
        PG[f] = parts(f, B, L)
    for f, (B, L) in X.items():
        BS[f] = sorted(x[0] for x in B)
        for a, b, k, d in B:
            for m in re.finditer(r'\\label\{([^}]*)\}', '\n'.join(L[a - 1:b])):
                labels[m.group(1)] = (f, a)
                LBL[m.group(1)] = url(f, a)
    PN = collections.Counter(pof(q['f'], q['a']) for q in Q if q['f'] in X)
    ctx = {'labels': labels}
    D = {}
    define(tok(PRE), D)
    tot = sum(v[2] for v in V.values())

    def nav(cur):
        o = [f'<nav><h1>Graypaper ↔ Lean</h1><div class="pin"><a href="{GT}">GP {T} ({R[:7]})</a> · <a href="{VT}{sha}">model {sha[:7]}</a>{" + local changes" if dirty else ""} · {tot} anchors</div>']
        o.append(f'<a href="index.html" class="{"on" if cur == "index" else ""}">index</a>')
        for f in O:
            c, h, n = V[f]
            P = PG[f]
            k = 'on' if cur == P[0][2] and len(P) == 1 else 'up' if cur in {x[2] for x in P} else ''
            o.append(f'<a href="{P[0][2]}" class="{k}{" z" if not n else ""}">{f[:-4]}<i>{n or ""}</i></a>')
            for st, tt, fn in P if len(P) > 1 else []:
                o.append(f'<a href="{fn}" class="sub{" on" if cur == fn else ""}{" z" if not PN[fn] else ""}">{html.escape(tt)}<i>{PN[fn] or ""}</i></a>')
        return ''.join(o) + '</nav>'

    def page(title, cur, body, extra='', pp=''):
        return (f'<!DOCTYPE html><html><head><meta charset="utf-8"><title>{title}</title><style>{CSS}</style>{MJ}</head>'
                f'<body>{nav(cur)}<main>{extra}{body}</main><script>{"var GPP=" + pp + ";" if pp else ""}{JS}</script></body></html>')

    for f in O:
        B, L = X[f]
        qs = sorted([q for q in Q if q['f'] == f], key=lambda q: (q['a'], q['p'], q['k']))
        rows = {x[2]: [] for x in PG[f]}
        cols = '1fr'
        en = 0
        for a, b, k, d in B:
            raw = '\n'.join(L[a - 1:b])
            if k == 'def':
                define(tok(raw), D)
            cov = any(q['a'] <= b and a <= q['b'] for q in qs)
            here = [q for q in qs if a <= q['a'] <= b]
            seen = {}
            for q in here:
                key = (q['p'], q['s'], q['e'])
                if key in seen:
                    seen[key]['ks'].add(q['k'])
                else:
                    seen[key] = dict(q, ks={q['k']})
            cards = ''.join(card(q, F, N, sha, a) for q in sorted(seen.values(), key=lambda q: ({'decl': 0, 'arm': 1, 'part': 2, 'note': 3}[q['kind']], q['n'])))
            try:
                x = expand(tok(raw), D) if k not in ('def', 'com', 'struct', 'rule', 'lopen', 'lclose', 'tfoot') else raw
            except RuntimeError:
                x = raw
            s = False
            if k == 'h':
                m = re.match(r'\s*\\(section|subsection|subsubsection|paragraph)\*?', x)
                tt, j = arg(x, m.end())
                lv = {'section': 2, 'subsection': 3, 'subsubsection': 4, 'paragraph': 5}[m.group(1)]
                g = f'<h{lv}>{tex(tt, ctx)}</h{lv}>'
            elif k == 'p':
                g = '<p>' + tex(x, ctx) + '</p>'
            elif k == 'eq':
                g = math(x, True)
            elif k == 'item':
                y = re.sub(r'^\s*\\item\b', '', x)
                lb = ''
                if y.lstrip().startswith('['):
                    y = y.lstrip()
                    lb, j = bracket(y, 0)
                    y = y[j:]
                en += 1
                bullet = {'description': '', 'enumerate': f'{en}.'}.get(d, '•')
                g = f'<div class="item">{bullet} ' + (f'<b class="lb">{tex(lb, ctx)}</b>' if lb else '') + tex(y, ctx) + '</div>'
            elif k == 'thead':
                cols = colspec(raw)
                hd = re.sub(r'^\s*\\begin\{[^}]*\}(\[[^\]]*\])?\{((?:[^{}]|\{[^{}]*\})*)\}', '', x)
                hd = re.sub(r'\\end(first)?head', '', hd)
                g = (f'<div class="tr" style="grid-template-columns:{cols}">' + ''.join(rowhtml(hd, ctx, True)) + '</div>') if strip_row(hd).strip() else ''
                s = not g
            elif k == 'row':
                g = f'<div class="tr" style="grid-template-columns:{cols}">' + ''.join(rowhtml(x, ctx)) + '</div>'
            elif k == 'com':
                g = '<div class="com">' + html.escape(raw) + '</div>'
            elif k == 'def':
                g = f'<details class="def"><summary>macro definitions ({b - a + 1} lines)</summary><pre>{html.escape(raw)}</pre></details>'
                s = True
            else:
                en = 0 if k == 'lopen' else en
                g = ''
                s = True
            c = cmt(raw) if k != 'com' else []
            if c:
                g += '<div class="com">' + html.escape('\n'.join(c)) + '</div>'
                s = False
            rn = f'{a}' if a == b else f'{a}–{b}'
            rows[pof(f, a)].append(f'<div class="r{" cov" if cov else ""}{" s" if s else ""}" id="L{a}"><div class="ln" title="show TeX">{rn}<a class="pl" href="#L{a}" title="link to {f}:{a}">#</a></div>'
                        f'<div class="gp">{g}<pre class="raw">{html.escape(raw)}\n<a href="{GU}{f}#L{a}-L{b}">{f}:{a}-{b} on GitHub</a></pre></div>'
                        f'<div class="lean">{cards}</div></div>')
        c, h, n = V[f]
        P = PG[f]
        tg = '<label><input type="checkbox" id="only"> linked only</label><label><input type="checkbox" id="struct"> TeX scaffolding</label>'
        for i, (st, tt, fn) in enumerate(P):
            if len(P) == 1:
                hdr = (f'<header><h2>{f}</h2><span>{len(L)} lines · {h}/{c} blocks linked · {n} anchors</span>'
                       f'<span><a href="{GU}{f}">source at {R[:7]}</a></span>{tg}</header>')
            else:
                z = P[i + 1][0] - 1 if i + 1 < len(P) else len(L)
                bl = [x for x in B if st <= x[0] <= z and x[2] in CONTENT]
                hc = sum(any(q['a'] <= x[1] and x[0] <= q['b'] for q in qs) for x in bl)
                pn = ((f'<a href="{P[i - 1][2]}">← {html.escape(P[i - 1][1])}</a>' if i else '') +
                      (f'<a href="{P[i + 1][2]}">{html.escape(P[i + 1][1])} →</a>' if i + 1 < len(P) else ''))
                hdr = (f'<header><h2>{f} › {html.escape(tt)}</h2><span>lines {st}–{z} of {len(L)} · {hc}/{len(bl)} blocks linked · {PN[fn]} anchors</span>'
                       f'<span><a href="{GU}{f}#L{st}-L{z}">source at {R[:7]}</a></span>{tg}<span class="pn">{pn}</span></header>')
            d = [k for k, v in collections.Counter(re.findall(r' id="([^"]*)"', ''.join(rows[fn]))).items() if v > 1]
            if d:
                raise SystemExit(f'{fn}: duplicate ids {d[:5]}')
            open(os.path.join(out, fn), 'w').write(page(f'{f}{" › " + tt if tt else ""} — GP ↔ Lean', fn, ''.join(rows[fn]), hdr,
                                                       '[' + ','.join(f'[{x[0]},"{x[2]}"]' for x in P) + ']' if len(P) > 1 else ''))
    ix = ['<header><h2>Graypaper ' + T + ' ↔ polkavm-semantics</h2><span>click a file; each GP block shows the Lean that cites it</span></header>',
          '<table class="ix"><tr><th>file</th><th>lines</th><th>linked blocks</th><th></th><th>anchors</th></tr>']
    for f in O:
        c, h, n = V[f]
        ix.append(f'<tr><td><a href="{f[:-4]}.html">{f}</a></td><td>{len(X[f][1])}</td><td>{h}/{c}</td>'
                  f'<td><span class="bar" style="width:{int(120 * h / c) if c else 0}px"></span></td><td>{n}</td></tr>')
    ix.append('</table>')
    open(os.path.join(out, 'index.html'), 'w').write(page('GP ↔ Lean', 'index', ''.join(ix)))


PRE = ''


def main():
    global PRE
    g, dp = sys.argv[1], sys.argv[2]
    out = sys.argv[3] if len(sys.argv) > 3 else None
    O, X0 = files(g)
    PRE = sh('git', '-C', g, 'show', R + ':preamble.tex')
    X = {f: seg(t) for f, t in X0.items()}
    N = decls(dp)
    F = lean(N)
    Q = anchors(N, F)
    E = check(O, X, N, F, Q)
    V = coverage(X, Q)
    for e in E:
        print('ERROR', e)
    for f in O:
        c, h, n = V[f]
        if n:
            print(f'{f:<24} {h:>4}/{c:<4} blocks linked, {n} anchors')
    print(f'{len(Q)} anchors, {len(E)} errors')
    if E:
        sys.exit(1)
    if out:
        sha = sh('git', 'rev-parse', 'HEAD').strip()
        dirty = sh('git', 'status', '--porcelain', '--', 'Pvm.lean', 'Pvm').strip()
        if dirty:
            print(f'warning: Pvm has uncommitted changes; card links point at {sha[:7]} and may be off')
        render(O, X, N, F, Q, V, out, sha, dirty)
        if UNK:
            print('unhandled TeX in text:', ' '.join(f'\\{k}:{v}' for k, v in UNK.most_common()))
        print('wrote', out)


main()
