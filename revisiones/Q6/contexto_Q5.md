## Q5. Error óptimo con preparación común

**Teorema candidato.** Trabajamos sobre $\mathbb Z$ con celdas idénticas
de dimensión finita. Cada ley es un $*$-automorfismo del álgebra
cuasilocal que conmuta con las traslaciones. La regla y su inversa llevan
cada observable local a un entorno de radio acotado de su soporte.
El ínfimo permite pistas auxiliares de dimensión finita en estado tracial
y un registro formado por un cúbit estacionario en cada una de $m$ celdas
consecutivas, como en VI-C. La cota inferior vale para cualquier registro
local fijo de la dimensión indicada.

Sea $d=2^m$ y sea
$P=|v\rangle\langle v|$ el mismo estado puro de los $m$ cúbits bajo ambas
leyes. El resto de la red está en el estado tracial producto. Se elige una
vez cada regla unitaria local homogénea reversible de tiempo discreto y se
lee sólo el registro preparado, en un instante conocido. Con dos leyes
equiprobables y medición final arbitraria dependiente de $t$,

$$
\inf_{\alpha_0,\alpha_1,v}\limsup_{t\to\infty}P_{\rm err}^{\rm opt}(t)
=\frac{1}{2d}.
$$

### 1. Una desigualdad para promedios de tiempos

Sea $\tau$ la traza producto normalizada. Es invariante bajo cada
automorfismo de la red, pues $\tau\circ\alpha$ también es una traza normalizada y toda traza normalizada restringida a cualquier
álgebra matricial local es la traza normalizada usual. Escribimos $\alpha$
en el sentido de evolución de densidades. Para un efecto local $0\le M\le I$
del registro, la probabilidad en el tiempo $t$ es
$d\,\tau(M\alpha^t(P))$, ya que la densidad inicial respecto de $\tau$ es $dP$.

Tomemos $M=|w\rangle\langle w|$ con $w$ unitario y
$C=|v\rangle\langle w|$. Para tiempos enteros $n_1,\ldots,n_N$ denotemos
por $A,B,D$ los promedios de las imágenes de $P,M,C$ respectivamente.
En el soporte finito conjunto,

$$
\begin{pmatrix}A&D\\D^*&B\end{pmatrix}\ge0,
\qquad
\tau(AB)\ge |\tau(D)|^2=\frac{|\langle w,v\rangle|^2}{d^2}.
$$

En efecto, el bloque inicial es el producto exterior de $(v,w)$ consigo
mismo, y la positividad se conserva al evolucionar y promediar.
Para $h>0$, el complemento de Schur tras sumar $hI$ a ambas diagonales da
$D=(A+hI)^{1/2}K(B+hI)^{1/2}$ con $\|K\|\le1$.
Por ciclicidad y Cauchy–Schwarz para la traza,

$$
|\tau(D)|^2\le \tau(K^*K)\,\tau((A+hI)(B+hI))
\le \tau((A+hI)(B+hI)).
$$

Basta hacer $h\downarrow0$. La desigualdad es lineal en $M$ una vez
eliminado $D$, así que por descomposición espectral vale para todo efecto,
con lado derecho $\operatorname{Tr}(MP)/d^2$. Aquí $\operatorname{Tr}$
es la traza ordinaria del registro.

### 2. Un límite común alcanzable en tiempos positivos

En la completación para $\langle X,Y\rangle=\tau(X^*Y)$ cada regla induce
un unitario $U_\theta$, ya que preserva el producto interno por invariancia
de la traza y es sobreyectiva por reversibilidad. Consideremos su suma directa $U=U_0\oplus U_1$.
Hay enteros crecientes $n_j$ con $U^{n_j}\to T$ débilmente como operadores.
En efecto, el espacio es separable por densidad de las matrices locales.
Se extrae por diagonalización para los coeficientes de una familia densa
numerable y se extiende por la cota uniforme uno. El límite es diagonal
por bloques, con componentes $T_\theta$.

Para cada $i$ fijo, y después al hacer crecer $i$,

$$
\lim_{i\to\infty}\lim_{j\to\infty}
\langle X,U^{n_j-n_i}Y\rangle
=\lim_{i\to\infty}\langle U^{n_i}X,TY\rangle
=\langle TX,TY\rangle .
$$

Escogiendo $j(i)>i$ con $t_i=n_{j(i)}-n_i\ge i$ y error interior menor
que $1/i$ para las entradas de ambas salidas ($X$ recorre
una base hermítica del registro e $Y=P$ en el bloque correspondiente),
obtenemos estados límite $\rho_\theta$ en norma traza con

$$
\operatorname{Tr}(M\rho_\theta)
=d\langle T_\theta M,T_\theta P\rangle .
$$

Para aplicar el paso 1 necesitamos promedios que converjan **en norma**
a esos mismos vectores. Para el vector conjunto formado por las imágenes
de la base y de $P$ bajo ambas leyes, restemos su límite débil. Resulta
una sucesión acotada $z_j$ débilmente nula. Elegimos sucesivamente una
subsucesión con $|\langle z_{j_k},z_{j_l}\rangle|\le 1/k$ para $l<k$,
posible porque en cada paso hay finitas restricciones. El cuadrado de la
norma de su promedio es $O(1/N)$ al expandir la suma doble. Así, usando
los tiempos $n_{j_k}$ en el paso 1, $A\to T_\theta P$ y $B\to T_\theta M$
en norma de Hilbert. Por continuidad del producto interno,

$$
\operatorname{Tr}(M\rho_\theta)\ge\operatorname{Tr}(MP)/d,
\qquad \rho_\theta\ge P/d .
$$

### 3. Decisión y saturación

Ambas salidas límite contienen el mismo operador positivo de traza $1/d$.
Si $M$ decide la ley 1, el error límite para esa lectura es al menos
$\operatorname{Tr}((M+I-M)P)/(2d)=1/(2d)$.
La convergencia en norma traza controla uniformemente todos los efectos
porque $|\operatorname{Tr}(M X)|\le\|X\|_1$. Por tanto la optimización
en cada instante conserva la cota en esta sucesión y el límite superior
es al menos ese valor. No se afirma una cota para la media temporal.

Para alcanzar la igualdad, cuantícese [VI-C](IDENTIFICABILIDAD.md#vi-c-construcción)
por desplazamiento de la pista $x$ y, sólo bajo la segunda ley, CNOT de
cada control desplazado a su $y$ local. Con $y_1,\dots,y_m$ preparados
en ceros, las entradas son diagonales. Para $t\ge1$ las salidas son $P$
e $I/d$, pues cada paridad $y_i(t)$ tiene un bit nuevo $x_{i-1}(0)$
ausente de las anteriores. Aceptar la primera ley sólo sobre $P$ da
$1/(2d)$. Para dos cúbits resulta $1/8$. Q4 compara preparaciones para
otras leyes fijas y sigue dando $3/8$ en su ejemplo coherente.

También basta un circuito de profundidad finita. Añádase una pista tracial
$z$. Primero se intercambian $x_i,z_i$ en cada celda y después $z_i,x_{i+1}$
en todos los enlaces. Los pares de cúbits de la segunda capa son disjuntos.
Justo antes de la capa opcional de CNOT, $x_i$ contiene el antiguo $x_{i-1}$
y $z_i$ el antiguo $z_{i+1}$. La pista $z$ nunca controla la lectura.

