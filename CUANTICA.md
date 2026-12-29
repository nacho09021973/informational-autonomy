# Registros e identificabilidad cuántica

29 de diciembre de 2026 · Exploración sin reivindicación de prioridad. Q5 tuvo una revisión ciega por IA de su versión inicial. [Contrato clásico VI](IDENTIFICABILIDAD.md) · [Controles](verificar.py) · [Salida](resultados.txt)

**Resultado central (Q4).** Con las mismas dos leyes locales reversibles y el mismo entorno tracial, el error óptimo al leer un registro de dos cúbits es $1/2$ si se prepara un vector de la base computacional y $3/8$ para una superposición específica. Ambas preparaciones son puras. Esto compara preparaciones para un par fijo de leyes. Q5 propone una demostración de la cota óptima sobre leyes.

Los ejemplos Q1–Q4 tienen contratos diferentes. Q1 trata de compatibilidad. Q2 muestra una ambigüedad por falta de acceso. Q3 compara dos instrumentos posibles con intervenciones. Q4 elimina las intervenciones intermedias. Ninguno deriva una geometría, selecciona un resultado individual ni construye un agente que implemente por sí mismo la lectura óptima.

## Motivación y criterio de compatibilidad

[Stoica, arXiv:2612.41271v1](https://arxiv.org/abs/2612.41271v1), pp. 18–19, propone asignar observables progresivamente. Su ecuación (18) exige ortogonalidad de los subespacios evolucionados para tiempos distintos. Para un vector unitario del subespacio inicial, la continuidad fuerte da $\langle\psi(t)|\psi(t+\epsilon)\rangle\to1$. La ortogonalidad exacta para todo $\epsilon\ne0$ es incompatible con ese límite. Aquí estudiamos qué se puede inferir de registros concretos.

Sea $V$ una isometría de preparación y evolución. Un registro exacto de $A$ satisface $RV=VA$ en toda la entrada admisible. Si $SV=VB$ y $[R,S]=0$, entonces $V[A,B]=[R,S]V=0$ y $[A,B]=0$. Basta un par de representantes que conmuten. Para deducirlo de la localidad hay que comprobar la separación **entre** familias.

## Q1. Registros que se cruzan

Numeramos un cuadrado de cuatro cúbits por filas. Usamos Pauli $X,Z$ y la codificación $V|0\rangle=|\Phi^+\rangle^{\otimes2}$, $V|1\rangle=|\Phi^-\rangle^{\otimes2}$, con $|\Phi^\pm\rangle=(|00\rangle\pm|11\rangle)/\sqrt2$.

- Las filas $X_1X_2,X_3X_4$ representan $Z$ lógico.
- Las columnas $Z_1Z_3,Z_2Z_4$ representan $X$ lógico.
- Cada fila comparte un cúbit con cada columna. Los operadores cruzados anticonmutan.

Con $H=Z_1Z_2+2Z_3Z_4+3X_1X_3+5X_2X_4$ los cuatro operadores conmutan con $H$. Por ello las identidades de registro persisten para $V_t=e^{-itH}V$, aunque la imagen de $V$ no sea invariante. Son paridades disponibles para lectura, sin cuatro lectores autónomos. El solapamiento impide deducir compatibilidad de la redundancia sola. Véase [Riedel, PRL 118, 120402 (2017)](https://doi.org/10.1103/PhysRevLett.118.120402) y, para el contexto, [Ollivier, Poulin y Zurek](https://arxiv.org/abs/quant-ph/0408125).

## Q2. Un portador y dos memorias

En una línea con fuente $(a,b)$ en 0 y memorias $m,n$ en 1 y 2, un portador avanza una posición por paso. Antes de avanzar, en 0 hace $c\gets c\oplus a$, en 1 hace $m\gets m\oplus c$ y en 2 hace $n\gets n\oplus c$. El vacío no actúa. La inversa retrocede y repite la puerta local. La permutación se extiende linealmente a una unitaria.

Desde $m=n=c=0$ y posición 0, tras tres pasos los valores son $(a,b,a,a,a)$ y las memorias ya no cambian. Para superposiciones se conserva la combinación lineal de esas salidas. Se registra $Z_A$, sin copiar un estado cuántico arbitrario. Las extensiones maximales generadas por $(Z_A,Z_B)$ y $(Z_A,X_B)$ coinciden en la información registrada. Una Hadamard sobre el sector inaccesible $B$ las relaciona. Este ejemplo deja intacta la pregunta de unicidad módulo simetrías. La pista inicialmente vacía con un único portador es una preparación extra que [VI-E](IDENTIFICABILIDAD.md#vi-e-límites) excluye.

## Q3. Dos pares inequivalentes de bases

Usamos la base computacional y las columnas de

$$
U_z=\frac12\begin{pmatrix}
1&1&1&1\\
1&z&-1&-z\\
1&-1&1&-1\\
1&-z&-1&z
\end{pmatrix},\qquad z\in\{1,i\}.
$$

Se prepara un vector computacional. En cada paso se elige entre las dos bases del modelo y se realiza una medición proyectiva de rango uno con actualización de Lüders. Repetir base repite resultado y cambiar de base da una distribución uniforme. Multiplicar estas probabilidades condicionales prueba igualdad de todas las historias finitas, incluso si las elecciones dependen del registro clásico anterior.

Para $M=2U_z$, los productos $M_{ij}M_{kl}\overline{M_{il}M_{kj}}$ forman los conjuntos $\{1,-1\}$ y $\{1,-1,i,-i\}$. El [invariante de Haagerup](https://chaos.if.uj.edu.pl/~karol/hadamard/d/haagerup-set.html) cancela fases de filas y columnas y admite sus permutaciones. La conjugación tampoco identifica estos conjuntos. Así, con la referencia computacional fijada como conjunto, los pares son inequivalentes incluso bajo antiunitarias.

Los ocho proyectores tienen rango lineal conjunto 7. Los productos $P_jQ_k$ de proyectores de bases distintas generan linealmente las 16 dimensiones complejas de las matrices, pues son múltiplos no nulos de $|j\rangle\langle u_k|$. Poder medir por separado los proyectores no proporciona acceso coherente a esos productos. Preparar $v=(|0\rangle+|1\rangle)/\sqrt2$ rompe la equivalencia. La segunda columna tiene probabilidad $1/2$ o $1/4$. Aquí $|j\rangle$ etiqueta los cuatro estados computacionales desde cero.

## Q4. Registro interno y entorno tracial

Cada celda de $\mathbb Z$ contiene un registro estacionario de dimensión cuatro y un control móvil de dimensión cuatro. El registro del origen empieza en $\rho$. Todos los demás factores, incluidos los controles, están en el estado producto máximamente mezclado, independiente de la ley. El paso común a todas las celdas desplaza los controles una posición a la derecha y después aplica localmente

$$
G_z=\sum_{k=0}^3 |k\rangle\langle k|\otimes W_z^k,\qquad
W_z=U_z\,\mathrm{diag}(1,i,-1,-i)\,U_z^\dagger .
$$

Es una regla unitaria de radio uno en tiempo discreto. La inversa aplica $G_z^\dagger$ y deshace el desplazamiento. No hay reinicialización ni intervenciones posteriores. Los controles llegan uniformes e independientes porque parten diagonales, conservan su etiqueta y sólo han cruzado registros máximamente mezclados. No vuelven al origen.

Para la lectura del registro estacionario del origen en un solo instante, la evolución reducida es

$$
\mathcal E_z(\rho)=\frac14\sum_{k=0}^3 W_z^k\rho W_z^{-k}
=\sum_{j=0}^3 Q_j\rho Q_j,\qquad Q_j=U_z|j\rangle\langle j|U_z^\dagger .
$$

La suma de las cuatro raíces de la unidad anula los elementos fuera de la diagonal en esa base. Por tanto $\mathcal E_z^t=\mathcal E_z$ para todo entero $t\ge1$. La pérdida de fase es local. La evolución global sigue siendo reversible.

Para cualquier estado diagonal computacional la salida es $I_4/4$ en ambas leyes. Para $v$ de Q3 las salidas tienen diferencia

$$
\Delta=\mathcal E_1(|v\rangle\langle v|)-\mathcal E_i(|v\rangle\langle v|)
=\frac18\begin{pmatrix}
0&1&0&-1\\
1&0&-1&0\\
0&-1&0&1\\
-1&0&1&0
\end{pmatrix}.
$$

Sus autovalores son $-1/4,0,0,1/4$. Con leyes equiprobables el error óptimo es $1/2-\|\Delta\|_1/4=3/8$. El proyector sobre $(1,1,-1,-1)^T/2$ obtiene probabilidades $1/2$ y $1/4$ y alcanza ese error al elegir la primera ley si se detecta. Es una lectura diferente de la de Q3.

**Alcance.** Se optimiza la medición final del registro indicado. No se entrega la trayectoria de los controles ni memoria externa. La coherencia se define respecto de la base computacional. La comparación no demuestra que haga falta entrelazamiento, que cualquier superposición mejore el error o que toda región ampliada dé la misma respuesta.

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

### 4. Contraste con una red finita

En cualquier red finita de dimensión total finita, para cada par fijo
de leyes, el límite superior del error óptimo es $1/2$. En efecto,
$U=U_0\oplus U_1$ es ahora una matriz unitaria. Por compacidad existe
una subsucesión $U^{n_j}$ convergente en norma a una unitaria $V$.
Entonces $t_j=n_{2j}-n_j\ge j$ y
$U^{t_j}=(U^{n_j})^*U^{n_{2j}}\to V^*V=I$.
Las dos salidas convergen a $P$ en esos mismos tiempos, por lo que el
error óptimo tiende a $1/2$ en la subsucesión. Nunca supera $1/2$ porque
se puede adivinar al azar. Esto prueba la igualdad para el límite superior,
incluso si en otros instantes hay discriminación perfecta.

En un anillo de longitud $L\ge m$, la construcción anterior retorna
exactamente a los $2L$ pasos. Cada control ha pasado dos veces por cada
objetivo y sus dos XOR se cancelan. El retorno persiste en todos los
múltiplos de $2L$. La saturación en la cadena infinita requiere que no
haya tal recirculación.

**Procedencia.** La [revisión ciega de Claude Opus 5.5](revisiones/Q5/informe_opus.md)
evaluó la [versión inicial](revisiones/Q5/Q5.md). Esta versión incorpora
la hipótesis de red infinita, explicita el circuito y deriva el caso finito.
La revisión de IA no equivale a arbitraje humano. Véase el
[contraste bibliográfico](ANTECEDENTES_Q5.md).

[Q6](Q6.md) estudia la lectura conjunta del registro y una región finita fija del entorno.

## Reproducción

Ejecutar **python verificar.py** desde la raíz con NumPy y sin optimización. Las funciones **registros_cuanticos** e **identificabilidad_cuantica** comprueban Q1–Q4. Q2 ensaya 288 inversiones y cuatro entradas durante 100 pasos. Q4 contrasta las dos formas del canal y su idempotencia sobre las 16 unidades matriciales. Las identidades analíticas anteriores son exactas. Los controles de matrices complejas usan tolerancia absoluta de $10^{-13}$ y rango numérico de NumPy. Para Q5, **cota_cuantica** comprueba la desigualdad del paso 1 mediante el promedio adjunto y enumera las entradas de VI-C para uno a cuatro cúbits y uno a seis pasos. También comprueba los intercambios y el retorno en anillos sobre una base binaria. Los ensayos finitos no demuestran las afirmaciones para todo tiempo.
