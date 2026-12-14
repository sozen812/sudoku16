"""Independent certificate replay and comparison with the Lean input lists."""
import ast
import csv
import re
import hashlib
from fractions import Fraction
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent
DATA = ROOT / "data"
DIGITS = "0123456789ABCDEF"
CELLS = range(256)
UNITS = [[i for i in CELLS if key(i) == j] for key in
         (lambda i: i//16, lambda i: i%16, lambda i: i//64*4+i%16//4)
         for j in range(16)]
PEERS = [set().union(*(u for u in UNITS if i in u)) - {i} for i in CELLS]

def check(ok, message):
    if not ok:
        raise ValueError(message)

def grid(name):
    lines = (DATA/name).read_text(encoding="ascii").splitlines()
    check(len(lines)==16 and all(len(line)==16 for line in lines), name)
    return "".join(lines)

def legal(board):
    return len(board)==256 and all({board[i] for i in u}==set(DIGITS) for u in UNITS)

def table(name):
    with (DATA/name).open(encoding="ascii", newline="") as f:
        return list(csv.DictReader(f))

def main():
    for line in (ROOT/'SHA256SUMS').read_text(encoding='utf8').splitlines():
        expected, name = line.split('  ', 1)
        check(hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==expected,name)
    p, g = grid('129.txt'), grid('xor.txt')
    check(legal(g) and all(g[i]==DIGITS[4*((i//64)^(i%4))+((i//16%4)^(i//4%4))]
                           for i in CELLS), 'XOR solution')
    src = (ROOT/'Large129.lean').read_text(encoding='utf8')
    ids = ast.literal_eval(re.search(r'def clues := (\[.*?\])\.map loc',src)[1])
    check(len(ids)==129 and ids==[i for i in CELLS if p[i]!='.'] and
          all(p[i]==g[i] for i in ids),'clues')
    moves = ast.literal_eval(re.search(r'def steps := moves (\[.*?\])',src)[1])
    steps = table('singles.csv')
    check(len(steps)==len(moves)==127,'step count')
    state = list(p)
    for n,(row,m) in enumerate(zip(steps,moves),1):
        i = int(row['index'])
        check(0<=i<256 and m==4*i and int(row['step'])==n and state[i]=='.','step')
        check(set(DIGITS)-{state[j] for j in PEERS[i]}=={row['digit']}=={g[i]},i)
        state[i]=g[i]
    check(''.join(state)==g,'completion')
    patches = ast.literal_eval(src.split('def rows := ',1)[1].split('.map fromInts',1)[0])
    alts = table('deletions.csv')
    check(len(alts)==129 and [x for x,_ in patches]==ids, 'deletion count')
    for (i,patch),row in zip(patches,alts):
        b = row['alternative']
        check(i==int(row['index']) and legal(b) and {j for j in ids if b[j]!=g[j]}=={i}, i)
        check(patch==[(j,int(b[j],16)) for j in CELLS if b[j]!=g[j]], 'patch')
    print('PASS: 129 clues, 127 naked singles, 129 deletion witnesses')
    mass = sum(Fraction((-1)**(i+j)*comb(6,i)*comb(9,j),1+2*i+3*j)
               for i in range(7) for j in range(10))
    bound = 256*(1-mass)
    check(182<bound<183,'comparison')
    print('Cooper-Kirkpatrick expression:', bound, '=>', int(bound))
    print('Run lake build to check both theorems, including the universal bound.')

if __name__=='__main__':
    main()
