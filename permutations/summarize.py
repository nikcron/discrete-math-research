"""Recompute the finite sampling table. Standard errors measure sampling only."""
from pathlib import Path
from math import sqrt,log,pi
from statistics import stdev
def rows(name):
 return [line.split() for line in Path(name+'.log').read_text().splitlines() if line.strip()]
def moments(row,index):
 return tuple(map(float,row[index:index+4]))
def pool(data,idx):
 # Within-group sum of squares plus the between-group sum of squares.
 n=sum(int(i[2]) for i in data)
 avg=sum(int(i[2])*float(i[idx]) for i in data)/n
 ss=sum((int(i[2])-1)*int(i[2])*float(i[idx+1])**2 + int(i[2])*(float(i[idx])-avg)**2 for i in data)
 return avg,sqrt(ss/(n*(n-1)))
def show(n,r):
 print(f'{n:>3}   {r[0]:.7f} ({r[1]:.7f})   {r[2]:+.7f} ({r[3]:.7f})')
u=rows('upper-series')
assert [int(i[3]) for i in u]==list(range(46660,46672)) and all(i[:3]==['U','55','5000000'] for i in u)
print('Upper')
for row in rows('series1'):show(row[1],moments(row,10))
p=pool(u,15)+pool(u,17);show(55,p)
print('Across-seed standard errors',*[stdev(float(i[j]) for i in u)/sqrt(len(u)) for j in (15,17)])
print('Upper mass at length 55',pool(u,13))
print('Lower')
for r in rows('lower-series'):show(r[1],moments(r,11))
q=moments(r,11)
print('Length 55 normalized first-mode product',complex(p[0],p[2])*complex(q[0],q[2]))
print('At a fixed first frequency, |s|²/(2 Re s) =',((log(log(2))/log(2))**2+(2*pi/log(2))**2)/(-2*log(log(2))/log(2)))
print('For the rate proof, the series in C_a, C_* and resulting C_* are')
print(sum((k+4)**2*(k+1)/2**k for k in range(500)),sum((k+4)**2*(k+2)/2**k for k in range(500)),sum((k+4)**2*(k+2)/2**k for k in range(500))*900*2.718282/(4*log(2)))
