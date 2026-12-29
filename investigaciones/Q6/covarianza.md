# Otra demostración de Q6 por covarianza

29 de diciembre de 2026. [Dictamen favorable de Claude Opus 5.6](../../revisiones/Q6_covarianza/informe_opus.md)
sobre la [versión enviada](../../revisiones/Q6_covarianza/prueba.md).
Se han incorporado tres precisiones de exposición. Sin arbitraje humano.
Véanse el [contrato Q6](../../Q6.md) y el [estudio de prioridad](prioridad.md).

## 1. Lema de matrices

Usamos trazas normalizadas, incluso entre dimensiones distintas. Sean
$0\le P,M\le I$ efectos y $T$ una aplicación lineal positiva, unital y que
preserva esas trazas, entre álgebras matriciales finitas. Definimos

$$
a=\tau(P),\quad m=\tau(M),\quad z=\tau(PM),\quad
x=\tau(T(P)T(M)),\quad y=\tau(T(I-P)T(I-M))=1-a-m+x .
$$

Las trazas de los productos son reales no negativas por ciclicidad. Entonces

$$
|z-x|\le\sqrt{xy}. \tag{A}
$$

**Prueba.** Diagonalícese sólo $T(P)$ en una base $e_j$. Cada
$\omega_j(B)=\langle e_j,T(B)e_j\rangle$ es un estado. Escribamos
$u_j=\omega_j(P)$, $v_j=\omega_j(M)$. Aplicando Cauchy–Schwarz del
estado a $P-u_jI$ y $M-v_jI$ y usando $P^2\le P$, $M^2\le M$,

$$
|\omega_j(PM)-u_jv_j|
\le\sqrt{u_jv_j}\sqrt{(1-u_j)(1-v_j)}.
$$

La media de $\omega_j(PM)$ es $z$. Las medias de $u_jv_j$ y
$(1-u_j)(1-v_j)$ son $x,y$ por la elección de base. Desigualdad
triangular y Cauchy–Schwarz para la media dan (A). No hace falta
diagonalizar $T(M)$ simultáneamente. Tampoco se requiere positividad completa.

## 2. Constantes exactas para varios resultados

Sean $T_i$ mapas como arriba con dominio común, posiblemente distintos
codominios, y $M_i$ una medición de $n\ge2$ resultados en el dominio,
$M_i\ge0$, $\sum_i M_i=I$. Póngase $X=\sum_i\tau(T_i(P)T_i(M_i))$.
En particular

$$
\boxed{\frac{a^2}{1+(n-2)(1-a)}\le X
\le\frac{a(n-a)}{1+(n-2)a}}. \tag{B}
$$

En efecto, $\sum z_i=a$ y $\sum y_i=n(1-a)-1+X$. Sumando (A) y aplicando
Cauchy–Schwarz una vez más,

$$
(a-X)^2\le X\,[n(1-a)-1+X].
$$

Cancelar $X^2$ da la primera cota. Aplicarla a $I-P$ sustituye $X$ por
$1-X$ y prueba la segunda. El valor absoluto en (A) permite elevar al cuadrado sin separar casos. Si sólo se usara la cota unilateral, para $X\ge a$ la cota inferior ya sería inmediata.

Si $T_i$ es una esperanza condicional que preserva la traza, su idempotencia
y la propiedad de bimódulo dan $\tau(T_i(P)T_i(M_i))=\tau(T_i(P)M_i)$.
Para mapas generales se está midiendo $T_i^*T_i(P)$, con adjunto para
las trazas normalizadas. **No** se ha probado (B) para salidas $T_i(P)$
arbitrarias. Dos unitarias pueden transportar un mismo estado a estados
ortogonales.

En el caso diagonal, elegir en cada átomo un índice que da el máximo
o el mínimo reproduce las dos constantes clásicas. Son óptimas como
cotas universales. Para $0<a<1$ racional, se toma un conjunto $A$ de
medida $a$ y se divide su complemento en $n-1$ partes iguales $B_j$.
Una esperanza conserva $1_A$ y cada otra promedia en $A\cup B_j$ y
en su complemento. En $A$ el máximo vale uno y fuera vale
$a/(a+(1-a)/(n-1))$, lo que da la cota superior. El complemento con
media cambiada da la inferior. Se realiza en matrices por diagonalización
y promedios en bloques (subálgebras diagonales constantes en cada bloque).
Se pueden elegir dimensiones múltiplos de los denominadores. Para medias
irracionales se aproxima por racionales y se ajusta la media mezclando el
efecto con $0$ o $I$ con un peso que tiende a cero. No se afirma saturación
en toda dimensión fija.

Escribamos $F_i=T_i^*T_i(P)$. Para $n=2$, la maximización sobre un
efecto y su complementario da

$$
\tau(|F_1-F_2|)\le 2a(1-a).
$$

En efecto, $F_1-F_2$ tiene traza cero y su parte positiva tiene la mitad
de la norma 1 tracial. Para $n>2$ las cotas representan objetivos distintos.
Para $a>0$ los estados equiprobables tienen densidades $F_i/a$ respecto
de $\tau$, o matrices de densidad $F_i/(da)$ respecto de la traza ordinaria
en dimensión $d$. El adjunto es positivo por autodualidad del cono positivo,
y el intercambio entre unitalidad y preservación de la traza da $\tau(F_i)=a$.
El cociente $X/(na)$ es el acierto al identificar el índice o el error
al excluirlo. Por (B), los errores óptimos cumplen

$$
p_{\rm discr}\ge\frac{a(n-1)^2}{n[1+(n-2)a]},\qquad
p_{\rm excl}\ge\frac{a}{n[1+(n-2)(1-a)]}.
$$

Ambos límites inferiores son $a/2$ si $n=2$. Para $n>2$ las dos
optimizaciones son distintas. No se deduce saturación dinámica para $n>2$.

## 3. De los mapas finitos al límite superior temporal de Q6

Fijemos ambas reglas, el estado y $R$. Como en [Q5, paso 2](../../CUANTICA.md#2-un-límite-común-alcanzable-en-tiempos-positivos),
$U=U_0\oplus U_1$ es unitario en la suma de espacios de Hilbert tracial.
Extraemos $U^{n_j}\to S$ débilmente como operadores para enteros crecientes,
por acotación y separabilidad. Denotamos sus bloques por $S_i$.

Para cada ley y una base hermítica de $R$, junto con $P$, formamos la
tupla de imágenes bajo $U_i^{n_j}$. Restando los límites débiles obtenemos
una única sucesión acotada débilmente nula. Elegimos una subsucesión
$j_k$ con productos internos de módulo a lo sumo $1/k$ frente a los
anteriores. El cuadrado de la norma del promedio es $O(1/N)$ al sumar
la diagonal y los pares. Así los mapas

$$
T_{i,N}(B)=N^{-1}\sum_{k=1}^N\alpha_i^{n_{j_k}}(B)
$$

convergen en norma 2 sobre esos vectores a $S_i B$. Para cada $N$
el soporte conjunto es finito por localidad. Cada mapa restringido a
la región inicial es positivo, unital y preserva la traza normalizada.
Por (B), con $n=2$, para toda lectura $M_0+M_1=I$ donde $M_i$ es el
resultado erróneo bajo la ley $i$,

$$
\sum_i\langle S_i M_i,S_i P\rangle
=\lim_N\sum_i\tau(T_{i,N}(P)T_{i,N}(M_i))\ge a^2. \tag{C}
$$

Falta justificar que ese límite de promedios de productos sirve para un
instante de lectura. Para cualquier par de vectores fijos,

$$
\lim_{k\to\infty}\lim_{l\to\infty}
\langle B,U^{n_l-n_k}P\rangle
=\lim_k\langle U^{n_k}B,SP\rangle
=\langle SB,SP\rangle ,
$$

colocando ambos vectores en el bloque correspondiente. Para cada $k$
elegimos $l(k)$ que aproxime el límite interior a menos de $1/k$ en
las dos bases finitas, con $t_k=n_{l(k)}-n_k\ge k$. No se usan promedios
como sustitutos del límite superior. En estos tiempos positivos convergen
ambos estados reducidos en norma traza por dimensión finita. El error
converge uniformemente sobre los efectos ya que su norma de operador es a
lo sumo uno. Por (C) el óptimo límite es al menos $a^2/(2a)=a/2$.
La construcción de Q5 ignorando el entorno alcanza la cota del límite
superior. Si $a=1$, ambas salidas son siempre traciales.

Este argumento evita el idempotente y el cálculo funcional de la primera
prueba. No exige que los dos autómatas conmuten. Tampoco permite elegir
$R$ en función del tiempo.

## 4. Relación con el cuadrado de Q6

En un estado con $u=\omega(P)$, $v=\omega(M)$ y
$w=\mathrm{Re}\,\omega(PM)-uv$, para cualquier $0<b<1$,

$$
(1-b)^2uv+b^2(1-u)(1-v)-2b(1-b)w\ge0
$$

por la misma desigualdad de covarianza y la media aritmético-geométrica.
El lado izquierdo es exactamente $uv-\omega(K_b(M))$ con $K_b$ de
[Q6, paso 2](../../Q6.md#2-identidad-para-proyecciones-que-no-conmutan)
cambiando $a$ por $b$. El término con $h$ tiene esperanza cero cuando
$\omega(P)=u$. Así se explica la constante sin reclamar que la identidad
operatorial sea un teorema publicado. Para $n$ resultados la suma da
$X\ge2ab-[1+(n-2)(1-a)]b^2$, óptima en $b=a/[1+(n-2)(1-a)]$
para $0<a<1$. En el caso binario $b=a$.

## 5. Por qué no basta acoplar los espectros

Sean $X,Z$ matrices de Pauli y $P=(I+(X+Z)/\sqrt2)/2$. Los mapas de desfasaje
$E_W(B)=(B+WBW)/2$ para $W=X,Z$ son esperanzas condicionales.
Conmutan, pues ambas composiciones anulan las tres matrices de Pauli
y conservan $I$. En cambio, sus imágenes $F=E_X(P)$ y $G=E_Z(P)$
no conmutan y $(F-G)^2=I/4$. Luego $\tau(|F-G|)=1/2$ alcanza la
cota con $a=1/2$. Es un caso concreto del ejemplo indicado en el
[informe de Q6](../../revisiones/Q6/informe_opus.md), comprobado aquí
algebraicamente.

Ambos espectros con sus pesos de traza son equiprobables en
$\ell=(1-1/\sqrt2)/2$ y $1-\ell$. Si dos probabilidades condicionales
clásicas del mismo evento tuvieran esas marginales, clasificando cada
una por umbral $1/2$ se equivocaría con probabilidad $\ell$ por
condicionamiento. Si las clasificaciones difieren, una se equivoca.
Por la unión, la diferencia absoluta esperada es a lo sumo
$2\ell/\sqrt2=(\sqrt2-1)/2<1/2$. La cota es alcanzable dando a dos
agentes la etiqueta de un bit justo con inversiones disjuntas de
probabilidad $\ell$ cada una, generadas independientemente del bit.
Esto descarta la reducción que conserva ambos espectros y el valor de
la distancia. No descarta todas las demostraciones clásicas posibles.

## Reproducción

Desde la raíz, con NumPy y SymPy, ejecutar
`python investigaciones/Q6/verificar_covarianza.py`.
El programa verifica las identidades escalares y el cúbit por cálculo
exacto. Ensaya (A), (B) y el promedio de diferencias temporales en 180
familias con 2, 3 o 5 efectos, dimensiones 2, 4 y 8, y semilla 69201.
Las pruebas numéricas no certifican el paso al infinito.
