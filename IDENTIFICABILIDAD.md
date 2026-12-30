# VI · Identificabilidad interna de la ley

**Derivaciones candidatas · 28 de diciembre de 2026.** Sin revisión independiente ni reivindicación de prioridad. El contrato es distinto del de [V-E a V-G](OBSERVADORES.md). Allí el lector es externo a la fuente y busca un signo. Aquí el registro forma parte del universo, evoluciona con él y debe distinguir entre leyes. Las cotas de un nivel no se trasladan al otro.

**Pregunta.** ¿Con qué error puede un registro finito, interno a un universo reversible, distinguir la ley que lo gobierna y conservar esa distinción?

**Respuesta candidata.** Con $m$ bits preparados y el resto del universo uniforme, el mejor error sostenido entre dos leyes equiprobables es exactamente $2^{-(m+1)}$, aunque se lea una región finita fija mayor que la preparada. Para $L$ leyes hay una cota análoga. Se alcanza siempre que se pueda leer además una variable no preparada, y también leyendo sólo lo preparado cuando $L-1$ divide a $2^m-1$. Sin preparación, el registro no contiene información sobre la ley.

## VI-A. Contrato

* El universo es un autómata celular reversible sobre $\mathbb Z$, con alfabeto finito. Su regla $F_\theta$ depende de $\theta\in\lbrace 0,1\rbrace$, equiprobable y fija en el tiempo.
* El registro $R$ es una región finita y fija con $|S|$ configuraciones posibles. Puede ser parte de las variables de unas celdas, no necesariamente celdas completas.
* En $t=0$ el registro está en un estado $s_0$, el mismo para ambas leyes. Las demás variables son independientes y uniformes, y su distribución no depende de $\theta$.
* No hay intervención posterior. La decisión se toma a partir de $R(t)$. Puede ser aleatoria y conocer $t$.

Se escribe $\mu$ para la medida uniforme sobre configuraciones, $A=\lbrace R=s_0\rbrace$ y $a=\mu(A)=1/|S|$. El estado inicial es $\mu$ condicionada a $A$. Como $F_\theta$ es biyectiva, preserva $\mu$. El error óptimo en el instante $t$ es

$$
P_{\rm err}(t)=\tfrac12\sum_{s}\min_\theta P_\theta(R(t)=s).
$$

## VI-B. Sin preparación no hay información

Si también $R$ empieza uniforme, la configuración completa tiene ley $\mu$ en todo instante y para ambas leyes. Por tanto

$$
I(\theta;R(t))=0\qquad\text{para todo }t,
$$

y lo mismo vale para cualquier región, incluido el universo entero. La memoria de un observador interno en el instante $t$ es parte de esa configuración.

La afirmación se refiere a un instante. Quien lee la historia de una celda en varios tiempos dispone de una memoria que este contrato no incluye en el universo, y sí puede distinguir leyes.

## VI-C. Construcción

Cada celda contiene dos bits $(x_i,y_i)$. Las dos leyes son

$$
x_i(t+1)=x_{i-1}(t),\qquad
y_i(t+1)=y_i(t)\oplus\theta\,x_{i-1}(t).
$$

Son homogéneas, de radio 1 y reversibles, con inversa $x_i(t)=x_{i+1}(t+1)$, $y_i(t)=y_i(t+1)\oplus\theta\,x_i(t+1)$. El registro es $R=(y_1,\ldots,y_m)$, preparado en $0^m$, luego $|S|=2^m$.

* Con $\theta=0$, $R(t)=0^m$ siempre.
* Con $\theta=1$, $y_i(t)=\bigoplus_{k=1}^{t}x_{i-k}(0)$. Para $t\ge1$ la fila $i$ contiene $x_{i-1}(0)$, que no aparece en las filas anteriores. Las $m$ formas lineales son independientes y $R(t)$ es uniforme.

La decisión «$\theta=0$ si y sólo si $R=0^m$» es óptima, y

$$
P_{\rm err}(t)=2^{-(m+1)}\qquad\text{para todo }t\ge1 .
$$

## VI-D. Cota inferior

**Teorema candidato.** Bajo el contrato VI-A, para todo par de leyes,

$$
\limsup_{t\to\infty}P_{\rm err}(t)\ge\frac{1}{2|S|}.
$$

**Demostración.** Sea $p_\theta(t)=P_\theta(R(t)=s_0)=\mu(A\cap F_\theta^{-t}A)/a$ la probabilidad de encontrar el registro en su estado inicial.

1. El operador $U_\theta f=f\circ F_\theta$ es unitario en $L^2(\mu)$ y $p_\theta(t)=\langle 1_A,U_\theta^t1_A\rangle/a$. Por el teorema espectral, $p_\theta$ es la transformada de Fourier de una medida positiva $\sigma_\theta$ en el círculo. Separando sus átomos de su parte continua, $p_\theta=\varphi_\theta+\psi_\theta$.
2. $\varphi_\theta(t)=\sum_z\sigma_\theta(\lbrace z\rbrace)z^t$ es casi periódica y $\varphi_\theta(0)$ es la masa atómica total. El átomo en $z=1$ es $\lVert\Pi_\theta1_A\rVert^2/a$, con $\Pi_\theta$ la proyección sobre las funciones invariantes. Las constantes son invariantes, luego ese átomo es al menos $\langle1_A,1\rangle^2/a=a$. Así $\varphi_\theta(0)\ge a$.
3. Dado $\eta>0$, por casi periodicidad conjunta el conjunto de tiempos $t>0$ con $|\varphi_\theta(t)-\varphi_\theta(0)|<\eta$ para ambas leyes tiene densidad inferior positiva.
4. Por el lema de Wiener, la media temporal de $|\psi_\theta|^2$ tiende a cero. Entonces $|\psi_\theta(t)|<\eta$ salvo en un conjunto de densidad nula.
5. Hay por tanto infinitos $t$ con $p_0(t),p_1(t)\ge a-2\eta$. En ellos $P_{\rm err}(t)\ge\tfrac12\min(p_0,p_1)\ge a/2-\eta$. Como $\eta$ es arbitrario, se obtiene la cota. ∎

Junto con VI-C, el ínfimo sobre leyes, preparaciones y decisiones del error límite superior con $|S|=2^m$ es

$$
\varepsilon_m^{\ast}=2^{-(m+1)},
$$

y se alcanza. Retener la distinción con error $\delta$ requiere $\lceil\log_2\bigl(1/(2\delta)\bigr)\rceil$ bits preparados. En particular, $P_{\rm err}(t)\to0$ es imposible con un registro finito.

VI-F extiende la cota a lecturas mayores y a varias leyes. Esta demostración se conserva porque es más corta y no usa el lema de solapamiento.

## VI-E. Límites

* **Fiabilidad por instante, no por historia.** En VI-C con $\theta=1$, la recurrencia de Poincaré implica que $R(t)=0^m$ infinitas veces con probabilidad 1. La decisión falla infinitas veces. Una corrección simultánea para todo tiempo es imposible en esa construcción.
* **La cota es para el límite superior, no para la media temporal.** Sean celdas aisladas de cuatro estados. Una ley recorre un ciclo de longitud 2, la otra uno de longitud 3, y sólo comparten $s_0$. El error es $1/2$ cuando $6$ divide a $t$ y cero en otro caso. Su media es $1/12$, menor que $1/(2|S|)=1/8$.
* **La región de lectura es finita y fija.** VI-F no cubre regiones que crecen con $t$ ni la lectura del universo entero. Para transformaciones generales que preservan la medida, la cota es falsa si se lee todo. Sean $T$ el desplazamiento de Bernoulli de bits justos, $\pi$ la inversión de todos los bits salvo $x_0$, $S=\pi^{-1}T\pi$ y $A=\lbrace x_0=1\rbrace$. Entonces $T^tA$ y $S^tA$ son disjuntos para todo $t\ne0$ y el error es cero. $S$ no es un autómata celular, y ese caso queda abierto.
* **El entorno uniforme es esencial.** Si $x_0(0)=1$ y todos los demás bits del universo son cero, el pulso escribe $y_1=\theta$ en el primer paso y después se aleja, sin volver a alterar ese bit. El error es cero para todo $t\ge1$. El coste está en la preparación del entorno.
* **El registro no es un agente.** Detecta si existe un acoplamiento que lo desordena. No prepara experimentos ni se prepara a sí mismo, y no se ha construido dentro del universo el mecanismo que lee los $m$ bits conjuntamente.
* **Dos leyes elegidas a propósito.** No se afirma que cualquier par de leyes reversibles sea distinguible.

## VI-F. Lectura ampliada y varias leyes

Se mantiene el contrato VI-A con dos cambios. Hay $L\ge2$ leyes equiprobables $F_1,\ldots,F_L$, y se lee cualquier región finita fija, contenga o no las variables preparadas. Sean $B_1,\ldots,B_N$ los sucesos que distingue esa lectura. Como antes, $a=\mu(A)=1/|S|$ mide sólo lo preparado.

**Lema de solapamiento (Dubins y Pitman, 1980).** Sea $\mu(A)=a$ y sean $f_i=E[1_A\mid\mathcal G_i]$ para $L$ sub-σ-álgebras cualesquiera. Entonces

$$
\int\max_i f_i\,d\mu\le\frac{a(L-a)}{1+a(L-2)}.
$$

El lema es conocido y no se reivindica. Para $L=2$ equivale a $\int\min(f,g)\,d\mu\ge a^2$ y a $E|f-g|\le2a(1-a)$. Ese caso tiene una prueba breve. Para $0<a<1$ sean $c=2a-a^2$, $D(u)=\max(c-u,0)$ y $\alpha(u)=D(u)/(1-u)$, con $\alpha(1)=0$. De $c\le1$ y $(u-a)^2\ge0$ se obtiene $u\,\alpha(u)\le\min(u,a^2)$ en $[0,1]$. Separando $A$ y su complementario resulta, en casi todo punto,

$$
\min(f,g)\ge c\,1_A-a^2\,1_{A^c}-(1_A-f)\,\alpha(f)-(1_A-g)\,\alpha(g).
$$

Los dos últimos términos tienen integral nula y queda $ac-a^2(1-a)=a^2$.

**Teorema candidato.** Bajo este contrato,

$$
\limsup_{t\to\infty}P_{\rm err}(t)\ \ge\ \frac{a(L-1)^2}{L\,(1+a(L-2))}.
$$

**Demostración.** Sea $U_i h=h\circ F_i$.

1. Si $h$ es autofunción de $U_i$, $|h|$ es invariante, de modo que truncar $h$ según $|h|$ da autofunciones acotadas. Éstas son densas en cada espacio propio. Sus productos y conjugadas también son autofunciones. Su espacio lineal es un álgebra con unidad, cuya clausura en $L^2(\mu)$ es $L^2(\mathcal K_i)$ para la σ-álgebra $\mathcal K_i$ que genera. La proyección sobre la parte puramente puntual es por tanto $E[\,\cdot\mid\mathcal K_i]$. No se usa ergodicidad.
2. Sean $f_i=E[1_A\mid\mathcal K_i]$ y $h_i=1_A-f_i$. La órbita conjunta $(U_1^{-t}f_1,\ldots,U_L^{-t}f_L)$ es casi periódica en norma. Los tiempos en que todas las componentes distan menos de $1/k$ de su valor inicial tienen densidad inferior positiva.
3. Las medidas espectrales cruzadas de $h_i$ con cada $1_{B_j}$ son continuas. Por el lema de Wiener, $|\langle U_i^{-t}h_i,1_{B_j}\rangle|<1/k$ para todo $i,j$ en un conjunto de densidad 1.
4. Se eligen $t_1<t_2<\cdots$ con $t_k$ en la intersección de ambos conjuntos. Como $P_i(B_j\text{ en }t)=\mu(A\cap F_i^{-t}B_j)/a=\langle U_i^{-t}1_A,1_{B_j}\rangle/a$, esa probabilidad tiende a $\frac1a\int_{B_j}f_i\,d\mu$ a lo largo de $t_k$.
5. La probabilidad óptima de acierto tiende entonces a

$$
\frac1{La}\sum_j\max_i\int_{B_j}f_i\,d\mu\ \le\ \frac1{La}\int\max_i f_i\,d\mu\ \le\ \frac{L-a}{L(1+a(L-2))},
$$

y su complemento a uno es la cota. ∎

Para $L=2$ se recupera $a/2=1/(2|S|)$. En VI-C el lector puede ignorar lo que no preparó, luego su error no supera $2^{-(m+1)}$ para $t\ge1$. Con dos leyes y $m$ bits preparados, el error sostenido óptimo es $2^{-(m+1)}$ sea cual sea la región finita fija que se lea, si contiene la preparada. Con dos leyes, por tanto, leer más entorno no reduce el error óptimo. Con más leyes sí puede reducirlo, como muestra VI-H.

## VI-G. Construcción para $L$ leyes

**Teorema candidato.** Sean $q=2^m$ y $L\ge2$ tal que $L-1$ divide a $q-1$. El error sostenido óptimo entre $L$ leyes equiprobables con $m$ bits preparados es

$$
\frac{(L-1)^2}{L\,(q+L-2)}.
$$

La cota inferior es VI-F con $a=1/q$. La construcción siguiente la alcanza.

**Construcción.** Sea $r=(q-1)/(L-1)$. Se reparten los $q-1$ estados no nulos en $L-1$ conjuntos disjuntos $B_1,\ldots,B_{L-1}$ de tamaño $r$. Cada celda contiene un símbolo $u_i\in\mathbb Z_{r+1}$ y un estado $s_i\in\lbrace0,\ldots,q-1\rbrace$. Sea $\sigma_0$ la identidad y, para $j\ge1$, sea $\sigma_j$ un ciclo de longitud $r+1$ sobre $\lbrace0\rbrace\cup B_j$ que fija los demás estados. La ley $j=0,\ldots,L-1$ es

$$
u_i(t+1)=u_{i-1}(t),\qquad s_i(t+1)=\sigma_j^{\,u_{i-1}(t)}\bigl(s_i(t)\bigr).
$$

* **Contrato.** Las leyes son homogéneas y de radio 1. La inversa es $u_i(t)=u_{i+1}(t+1)$, $s_i(t)=\sigma_j^{-u_i(t+1)}(s_i(t+1))$, también de radio 1. El registro es el estado $s$ de una sola celda, preparado en 0, con $|S|=q$.
* **Distribución.** Las potencias de $\sigma_j$ conmutan, luego $s(t)=\sigma_j^{V_t}(0)$, donde $V_t$ es la suma módulo $r+1$ de $t$ símbolos independientes y uniformes, procedentes de celdas distintas. Para $t\ge1$, $V_t$ es uniforme. Con $j=0$ el registro vale siempre 0. Con $j\ge1$ es uniforme en $\lbrace0\rbrace\cup B_j$.
* **Error.** Un valor en $B_j$ identifica la ley $j$. Sólo el 0 es ambiguo, y ahí lo óptimo es decidir $j=0$. Cada una de las otras $L-1$ leyes falla con probabilidad $1/(r+1)$. Como $r+1=(q+L-2)/(L-1)$, para todo $t\ge1$

$$
P_{\rm err}(t)=\frac{L-1}{L(r+1)}=\frac{(L-1)^2}{L(q+L-2)}. \qquad\blacksquare
$$

Para $L=2$ la condición se cumple siempre y resulta $1/(2q)$, como en VI-C. Como $q$ es par, $L-1$ ha de ser impar y $L$ par. El argumento vale igual para un registro de $q$ estados que no sea potencia de dos.

**El alfabeto no es fijo.** En VI-C el alfabeto microscópico tiene siempre cuatro símbolos y el registro crece ocupando $m$ celdas. Aquí el registro ocupa una sola celda y lo que crece es el alfabeto, con

$$
q(r+1)=\frac{q(q+L-2)}{L-1}
$$

símbolos por celda, es decir, del orden de $4^m/(L-1)$ para $L$ fijo. También crece la tabla de la regla, y $u_i$ no es en general un número entero de bits. Cada $m$ define por tanto una familia de universos distinta. No es un único universo con registros cada vez mayores. No se ha determinado si la cota se alcanza para $L>2$ con un alfabeto independiente de $m$.

**Alcance.** El teorema se limita a $L-1$ divisor de $2^m-1$. VI-H elimina esa condición a cambio de leer una variable más.

## VI-H. Cualquier número de leyes con lectura ampliada

**Teorema candidato.** Sean $q=2^m$, con $m\ge1$, y $L\ge2$ cualesquiera. Si se permite leer una región finita fija mayor que la preparada, el error sostenido óptimo entre $L$ leyes equiprobables con $m$ bits preparados es

$$
\frac{(L-1)^2}{L\,(q+L-2)}.
$$

La cota inferior es de nuevo VI-F con $a=1/q$, que no depende de cuánto se lea.

**Construcción.** Sea $n=q+L-2$. Cada celda contiene $u_i\in\mathbb Z_n$, $s_i\in\lbrace0,\ldots,q-1\rbrace$ y $w_i\in\lbrace1,\ldots,L-1\rbrace$. Sólo se prepara $s=0$ en una celda. Su $w$ es uniforme, como el resto del universo. Se leen $s$ y $w$ de esa celda. Para $j\ge1$ sea

$$
C_j=\lbrace(0,w):1\le w\le L-1\rbrace\cup\lbrace(s,j):1\le s\le q-1\rbrace,
$$

que tiene $n$ elementos. Sea $\sigma_0$ la identidad y $\sigma_j$ un ciclo de longitud $n$ sobre $C_j$ que fija los demás pares. La ley $j=0,\ldots,L-1$ es

$$
u_i(t+1)=u_{i-1}(t),\qquad (s_i,w_i)(t+1)=\sigma_j^{\,u_{i-1}(t)}\bigl((s_i,w_i)(t)\bigr).
$$

* **Contrato.** Las leyes son homogéneas y de radio 1, con inversa de radio 1, por la misma razón que en VI-G. Lo preparado es un solo estado entre $q$, luego $a=1/q$.
* **Distribución.** Todo par inicial $(0,w)$ está en $C_j$ para cada $j\ge1$. La suma de los símbolos recibidos es uniforme módulo $n$ para $t\ge1$, luego el par leído es uniforme en $C_j$ sea cual sea el $w$ inicial. Con $j=0$ el par no cambia y es uniforme entre los $L-1$ pares $(0,w)$.
* **Error.** Si $s\ne0$, el valor de $w$ identifica la ley. Si $s=0$, cada par $(0,w)$ tiene probabilidad $1/(L-1)$ con $j=0$ y $1/n$ con cualquier otra ley. Como $n\ge L>L-1$, lo óptimo es decidir $j=0$. Cada una de las otras $L-1$ leyes falla con probabilidad $(L-1)/n$, y para todo $t\ge1$

$$
P_{\rm err}(t)=\frac{L-1}{L}\cdot\frac{L-1}{q+L-2}. \qquad\blacksquare
$$

**La lectura ampliada es a veces necesaria.** Con un solo bit preparado y leyendo sólo ese bit, el error sostenido óptimo es $1-\frac{3}{2L}$. Para $L\ge3$ es mayor que la cota de VI-F, que vale $(L-1)^2/L^2$. En efecto, con dos resultados posibles la suma de los máximos es a lo sumo uno más la mayor distancia en variación total entre dos leyes. A lo largo de los tiempos $t_k$ de VI-F, el límite de esa distancia no supera $1-a=\frac12$ para ningún par. El acierto límite no supera entonces $\frac{3}{2L}$. Se alcanza para $t\ge1$ con la ley $\theta=0$ de VI-C como una de ellas y la ley $\theta=1$ como todas las demás. Éstas se hacen distintas entre sí mediante una pista adicional que no interactúa con las otras ni se lee.

**Qué cuesta.** El alfabeto tiene $q(L-1)(q+L-2)$ símbolos por celda y crece con $m$ y con $L$. Cuando $L-1$ divide a $q-1$, VI-G usa menos símbolos y no necesita leer $w$. Leer $w$ no equivale a haberlo preparado: es uniforme e independiente de la ley en $t=0$. No se ha determinado el error óptimo leyendo sólo lo preparado cuando $m\ge2$ y $L-1$ no divide a $q-1$.

## Control finito

El primer fragmento simula la regla de VI-C, enumera todas las condiciones iniciales del entorno que influyen en el bloque y compara el error óptimo exacto con $2^{-(m+1)}$. Cubre $m\le4$ y $1\le t\le8$, leyendo sólo $y$ o leyendo $x$ e $y$. El segundo simula la regla de VI-G y el tercero la de VI-H. Ambos comprueban la biyectividad en un anillo de dos celdas y el error exacto. Ninguno comprueba las cotas de VI-D y VI-F, que son asintóticas. No forman parte de `verificar.py`.

```python
from collections import Counter
from fractions import Fraction
from itertools import product

def ley(m, t, theta, leer_x):
    n = t + m + 1                      # anillo sin envoltura sobre el registro
    registro = range(t + 1, t + 1 + m)
    c = Counter()
    for x in product((0, 1), repeat=n):
        y = [0] * n                    # y fuera del registro no influye
        for _ in range(t):
            y = [y[i] ^ (theta & x[i - 1]) for i in range(n)]
            x = [x[i - 1] for i in range(n)]
        c[tuple(y[i] for i in registro)
          + (tuple(x[i] for i in registro) if leer_x else ())] += 1
    return c, 2 ** n

for leer_x in (False, True):
    for m in range(1, 5):
        for t in range(1, 9):
            p, n = ley(m, t, 0, leer_x)
            q, _ = ley(m, t, 1, leer_x)
            error = Fraction(sum(min(p[s], q[s]) for s in p), 2 * n)
            assert error == Fraction(1, 2 ** (m + 1)), (leer_x, m, t, error)
print("VI-C: 64 casos, error 2^-(m+1)")
```

```python
from collections import Counter
from fractions import Fraction
from itertools import product

def tabla(ciclo, q, n):                # tabla[k][s] = sigma^k(s)
    t = [list(range(q)) for _ in range(n)]
    for k in range(n):
        for i, s in enumerate(ciclo):
            t[k][s] = ciclo[(i + k) % len(ciclo)]
    return t

def paso(c, t):                        # celda = (u, s)
    return tuple((c[i - 1][0], t[c[i - 1][0]][c[i][1]]) for i in range(len(c)))

casos = 0
for q, L in ((2, 2), (4, 2), (4, 4), (8, 2), (8, 8), (16, 4), (16, 6), (16, 16)):
    assert (q - 1) % (L - 1) == 0
    r = (q - 1) // (L - 1)
    n = r + 1
    ciclos = [[0]] + [[0] + list(range(1 + j * r, 1 + (j + 1) * r)) for j in range(L - 1)]
    tablas = [tabla(c, q, n) for c in ciclos]
    celdas = list(product(range(n), range(q)))
    for t in tablas:
        assert len({paso(c, t) for c in product(celdas, repeat=2)}) == len(celdas) ** 2
    for T in (1, 2, 3):
        leyes = []
        for t in tablas:
            c = Counter()
            for u in product(range(n), repeat=T + 1):
                x = tuple((v, 0) for v in u)      # registro en la celda T
                for _ in range(T):
                    x = paso(x, t)
                c[x[T][1]] += 1
            leyes.append(c)
        acierto = Fraction(sum(max(c[s] for c in leyes) for s in range(q)), L * n ** (T + 1))
        assert 1 - acierto == Fraction((L - 1) ** 2, L * (q + L - 2)), (q, L, T)
        casos += 1
print(f"VI-G: {casos} casos, error (L-1)^2/(L(q+L-2))")
```

```python
from collections import Counter
from fractions import Fraction
from itertools import product

def paso(c, ley):                      # celda = (u, (s, w))
    return tuple((c[i - 1][0], ley[c[i - 1][0], c[i][1]]) for i in range(len(c)))

casos = 0
for q, L in ((2, 2), (2, 3), (2, 4), (2, 5), (4, 3), (4, 4), (4, 5), (8, 3), (8, 4)):
    n = q + L - 2
    pares = list(product(range(q), range(1, L)))
    leyes = []
    for j in range(L):
        ciclo = [(0, w) for w in range(1, L)] + [(s, j) for s in range(1, q)] if j else []
        ley = {(k, x): x for k in range(n) for x in pares}
        for k in range(n):
            for i, x in enumerate(ciclo):
                ley[k, x] = ciclo[(i + k) % n]
        leyes.append(ley)
        celdas = list(product(range(n), pares))
        assert len({paso(c, ley) for c in product(celdas, repeat=2)}) == len(celdas) ** 2
    for T in (1, 2):
        cuentas = []
        for ley in leyes:
            c = Counter()
            for u in product(range(n), repeat=T + 1):
                for w in range(1, L):         # w no preparado: se promedia
                    x = tuple((v, (0, w)) for v in u)
                    for _ in range(T):
                        x = paso(x, ley)
                    c[x[T][1]] += 1
            cuentas.append(c)
        acierto = Fraction(sum(max(c[x] for c in cuentas) for x in pares), L * (L - 1) * n ** (T + 1))
        assert 1 - acierto == Fraction((L - 1) ** 2, L * n), (q, L, T)
        casos += 1
print(f"VI-H: {casos} casos, error (L-1)^2/(L(q+L-2))")
```

## Antecedentes

Búsqueda preliminar en OpenAlex y alphaXiv, el 28 de diciembre de 2026. Una segunda búsqueda, ya con la constante fijada, localizó el lema de solapamiento. No se localizaron los enunciados de VI-D, VI-F y VI-G. Una tercera búsqueda, dedicada a VI-H, encontró su configuración estática, ya conocida, pero no su realización por un autómata reversible, homogéneo y de radio 1 para todo $t\ge1$. Sólo esa realización se propone como contribución candidata de VI-H. Nada de esto acredita novedad: los enunciados combinan ese lema con herramientas estándar de teoría ergódica.

- [Dubins y Pitman, 1980](https://doi.org/10.1007/BF00538887), *A maximal inequality for skew fields*, pp. 219–227. Origen del lema de solapamiento. En la investigación de Q6 se contrastaron los teoremas 1 y 1* en pasajes indexados del original (pp. 219–220). Véase [el informe](investigaciones/Q6/README.md).
- [Burdzy y Pitman, 2019](https://arxiv.org/abs/1903.07773). Proposición 2.4 y corolario 2.5, p. 6 de la versión de arXiv. La configuración estática de VI-G y VI-H no es original: es la que, según esa proposición y el ejemplo 2.3 (p. 5), alcanza la cota para cualquier $a$ y $L$, y que atribuyen a Dubins y Pitman. Consta del indicador de $A$ y de una «margarita» con centro $A$ y $L-1$ pétalos de igual medida. En VI-H, $w$ sirve para formar esos pétalos.
- [Kosloff y Sanadhya, 2025](https://arxiv.org/abs/2507.15528). Fallo de la recurrencia doble para transformaciones que no conmutan, relacionado con el contraejemplo de VI-E. Atribuyen el primer ejemplo a Furstenberg.
- [Cona, 2026](https://doi.org/10.5281/zenodo.24812767). Prepublicación sin revisión por pares. Identificabilidad de autómatas elementales desde la historia de una celda, con un observador externo. Prueba que las 28 reglas permutivas producen bits justos independientes y son indistinguibles. Plantea como abierto el caso reversible.
- [Gonda, Fankhauser y De les Coves, 2026](https://arxiv.org/abs/2608.25800). Observadores internos con dinámica reversible. Lo que aprenden depende de su estado inicial preparado. Estudian el estado de otro sistema, no la ley. El caso sin preparación es cercano a VI-B.
- [Hellman y Cover, 1970](https://doi.org/10.1214/aoms/1177696958). Error asintótico óptimo al distinguir dos hipótesis con memoria finita, sin exigir reversibilidad. Consultado sólo el resumen.
- [Aharonov, Ben-Or, Impagliazzo y Nisan, 1996](https://arxiv.org/abs/quant-ph/9611028). Límites del cómputo reversible con ruido. Consultado sólo el resumen.
- [Wolpert y Kipper, 2024](https://doi.org/10.3390/e26020170). Sistemas de memoria y segunda ley. Consultado sólo el resumen.

**Prioridad de revisión.** Los pasos 1 a 4 de VI-F, por una persona con formación en teoría ergódica. Contienen lo esencial de VI-D.

**Pregunta pendiente, con respuesta candidata en [Q7](manuscrito/Q7.pdf).** ¿Se mantiene la cota en autómatas celulares si la región de lectura crece con el tiempo? En el caso clásico de este documento, sí cuando las dos leyes conmutan. Si no conmutan, no queda ninguna cota que dependa sólo de $m$.
