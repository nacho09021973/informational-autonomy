"""Identidad de Q6 por aritmética polinómica exacta y pruebas matriciales."""
import sympy as sp

a,u=sp.symbols('a u')
D=a**2+(1-2*a)*u
s=a*(1-a)
b=a*(u-a)
# Coeficientes de I, P, M, PM+MP tras reducir P²=P, M²=M.
lhs=[a**2*D-u*a**2*(1-u),a**2*(1-u)-a**2*D,(u-a**2)*D,-s*D]
rhs=[b**2,s**2-2*b*s,D**2+2*b*D,-s*D]
assert all(sp.expand(x-y)==0 for x,y in zip(lhs,rhs))
print('Q6. Identidad exacta en I, P, M, PM+MP.')
