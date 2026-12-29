# Prioridad de las cotas matriciales para n resultados

29 de diciembre de 2026 · [Prueba por covarianza](covarianza.md) · [Investigación inicial](README.md)

**Dictamen.** He localizado por separado las constantes clásicas, el operador
matricial que basta estudiar y la optimización semidefinida. No he localizado
la cota conjunta (B) para las imágenes de un efecto común por una familia
arbitraria de esos operadores. La prioridad permanece abierta. La reducción
de abajo acota la posible aportación y ofrece una forma de buscar
contraejemplos bibliográficos sin usar la terminología del proyecto.

## Revisión y comprobaciones

[Claude Opus 5.6](../../revisiones/Q6_covarianza/informe_opus.md) examinó la
[segunda prueba](../../revisiones/Q6_covarianza/prueba.md) en una ronda
ciega con el [contexto de Q5 y Q6](../../revisiones/Q6_covarianza/contexto.md).
Herramientas `4a4fcca`. El dictamen favorable se refiere a validez matemática.
Esta nota de prioridad y la reducción a Scott son posteriores.

Se comprobaron las tres observaciones antes de incorporarlas. Para $X\ge a$
la cota inferior es automática porque su lado izquierdo es como mucho $a$.
Restar el límite superior de $X/(na)$ a uno da el error de discriminación.
La exclusión usa directamente el límite inferior del mismo cociente.
En la base de Pauli ambas composiciones de desfasajes conservan sólo la
identidad, pero las dos salidas tienen conmutador $[X,Z]/8\ne0$.
Las observaciones adicionales del revisor sobre dimensiones mínimas no
se usan como premisas ni se promueven aquí a resultados.

## 1. Qué objeto conocido basta estudiar

Sea $T:M_d\to M_k$ positivo, unital y preservador de las trazas
normalizadas. Su adjunto se toma para esos productos internos.
Para **un efecto fijado** $P$, elijamos una base propia de $T(P)$ y sean
$Q_j$ sus proyecciones de rango uno. Entonces $A_j=T^*(Q_j)$ son efectos
positivos que suman $I$ y $\mathrm{Tr}(A_j)=d/k$. Por dualidad,

$$
T^*T(P)=\sum_j\frac{\mathrm{Tr}(P A_j)}{\mathrm{Tr}(A_j)}A_j
=\mathcal F_A(P). \tag{1}
$$

En efecto, cada valor propio es $k\tau_k(Q_j T(P))=k\tau_d(A_jP)$.
La fórmula de la derecha es el operador de
[Scott, PDF pp. 6–7, ecs. (30) y (31)](https://arxiv.org/pdf/quant-ph/0604049#page=7).
También aparece como matriz de información de Fisher en
[Zhu, PDF p. 5, ec. (12)](https://arxiv.org/pdf/1406.6898#page=5).
[Hu, Choi y You, PDF p. 3, ec. (3)](https://arxiv.org/pdf/2107.04817#page=3)
usan la versión para conjuntos de bases aleatorias en tomografía de sombras.

La dependencia de $A$ en $P$ es esencial. Tomar $T$ identidad ilustra
que una única diagonalización no reproduce la identidad en todas las
entradas. Para (B), cada prueba usa un solo $P$, así que (1) basta.
El mapa $\mathcal F_A$ mide $A$ y prepara $A_j/\mathrm{Tr}(A_j)$.
Este hecho tampoco convierte la dinámica reversible de Q6 en una medida
seguida de preparación.

**Recíproco.** Para todo POVM de $k$ efectos de igual traza, tómese
$T(B)=\mathrm{diag}(\mathrm{Tr}(B A_j)/\mathrm{Tr}(A_j))_j$.
Es unital, positivo y preserva las trazas normalizadas. Su adjunto sobre
las proyecciones diagonales devuelve $A_j$, así que $T^*T=\mathcal F_A$.
La desigualdad universal (B) equivale por tanto a su caso de operadores
de Scott con efectos de igual traza. En realidad basta repetir la prueba
(A) para pesos $\mathrm{Tr}(A_j)/d$ y estados
$\omega_j(B)=\mathrm{Tr}(A_jB)/\mathrm{Tr}(A_j)$ para cubrir cualquier
POVM finito omitiendo los efectos nulos. La media ponderada de estos
estados es $\tau_d$ y la media de $\omega_j(P)\omega_j(M)$ es
$\tau_d(\mathcal F_A(P)M)$. La prueba ponderada conserva las constantes.

## 2. El antecedente que más se acerca a la formulación

[Heinosaari, Jivulescu y Nechita, PDF pp. 14 y 19–20, ecs. (13), (22)–(24)](https://arxiv.org/pdf/2202.00725#page=19)
estudian tanto el operador de Fisher como la altura
$h(B_1,\ldots,B_n)=\min_{Y\ge B_i}\mathrm{Tr}(Y)$ y su dual mediante un
POVM. Su objeto en el criterio de incompatibilidad es una familia de
superoperadores. Aquí se toma la altura de **las matrices obtenidas al
aplicar** los superoperadores al mismo efecto. El orden positivo entre
superoperadores de Hilbert–Schmidt no implica orden puntual entre sus
salidas. Por ejemplo, la identidad menos la proyección sobre escalares
es una proyección ortogonal en Hilbert–Schmidt, pero lleva una proyección
de rango uno a una matriz con autovalor $-1/d$ si $d>1$.

Con $F_i=\mathcal F_{A^{(i)}}(P)$ y $a=\mathrm{Tr}(P)/d$, la afirmación
que hay que localizar para anticipar la parte estática es exactamente

$$
\frac{h(F_1,\ldots,F_n)}{d}\le\frac{a(n-a)}{1+(n-2)a}. \tag{2}
$$

Por el dual de la altura se obtiene la cota superior de (B).
La inferior sigue sustituyendo $P$ por $I-P$. La proposición 5.13 del
mismo artículo da, para matrices positivas generales, la suma de las
trazas, que aquí sólo implica $h/d\le na$. Para $n=3$ y $a=1/2$ la
cota trivial combinada con $F_i\le I$ es uno, mientras (2) da $5/6$.

Una segunda huella para reconocer (A) usa $z=\tau(PM)$,
$w=\tau((I-P)(I-M))$ y $x=\tau(T(P)T(M))$.
Como $y=x+w-z$, al cuadrar (A) queda exactamente
$z^2\le x(z+w)$. Esta forma no requiere dividir por cero.
Si se suman los cocientes $z_i^2/(z_i+w_i)$ con denominador positivo,
Cauchy–Schwarz da la primera cota de (B), pues $\sum z_i=a$ y
$\sum w_i=(n-1)(1-a)$. Los términos de denominador nulo tienen $z_i=0$.
Esta vía confirma que la dificultad algebraica es baja.

## 3. Contraste adversarial con otros resultados

| Original | Qué acredita y qué falta |
|---|---|
| [Dubins y Pitman, pp. 219–220](https://link.springer.com/content/pdf/10.1007/BF00538887.pdf#page=1) y [Arieli et al., PDF pp. 4 y 19](https://tamuz.caltech.edu/papers/feasible.pdf#page=19) | Máximo de posteriores clásicos. El primero se consultó mediante pasajes indexados del original. Cubren el antecedente conmutativo. |
| [Bandyopadhyay et al., PDF p. 4, teorema 3](https://arxiv.org/pdf/1306.4683#page=4) | El mínimo iterado da un certificado para cada conjunto de estados. Para dos estados su expresión ya depende de la distancia de traza que se necesita controlar. No da por simple sustitución la dependencia exclusiva en $a,n$ para los $F_i$. |
| [Renes, PDF p. 3, ecs. (12)–(13)](https://arxiv.org/pdf/1707.01114#page=3) | Compara medición y recuperación óptimas con estrategias específicas para un conjunto dado. En (2) se maximiza sobre mediciones de lectura y se exige uniformidad sobre todos los operadores de preparación de la familia. |
| [Junge y Xu, PDF p. 3, teorema 0.1](https://arxiv.org/pdf/math/0505308#page=3) | Promedios ergódicos de una transformación en $L_p$ con $p>1$. Aquí hay una familia arbitraria y se controla el coste tracial. |
| [Caracterización de Fisher, PDF p. 3, teorema 1](https://arxiv.org/pdf/2512.15428#page=3) | Usa los valores propios de un operador para acotar un cociente de informaciones. No optimiza la altura de varias salidas. |
| [Perturbación estadística, PDF p. 4, teorema 1](https://arxiv.org/pdf/2607.15874#page=4) | La entrada se promedia según Haar para una medición dada. En (2) hay un mismo efecto arbitrario y distintas mediciones. |

## 4. Alcance y reproducibilidad

Búsqueda focalizada en web y texto completo de arXiv. Se buscaron
`Dubins Pitman maximal posterior`, `state exclusion mixed states common overlap`,
`noncommutative maximal inequality arbitrary family positive maps`,
`pretty good measurement recovery`, `frame superoperator POVM trace distance`,
`measurement shadow channel`, `Fisher information map height incompatibility`
y variantes con `state discrimination`. Se cotejaron las ecuaciones y los
teoremas indicados, sin rastreo exhaustivo de citas ni bases cerradas.
Los resultados negativos no certifican prioridad. Un antecedente de (2)
para medidas de igual traza sería suficiente, aunque nunca mencione Q6.

[verificar_marcos.py](verificar_marcos.py) usa NumPy, semilla 69202,
dimensiones de entrada 2, 3 y 4 y salidas de dimensión $kd$ para factores
$k$ de 1 a 5. Incluye la transposición seguida de una conjugación unitaria,
positiva y no completamente positiva: en dimensión dos, la transposición
parcial del estado de Bell tiene un autovalor $-1/2$, y la misma obstrucción
se incrusta en dimensiones mayores. Se contrastan (1), la normalización,
la forma sin raíz y las dos cotas en 300 mapas. [Salida](resultados_marcos.txt).
La comprobación de los 180 casos originales sigue en el
[expediente de la segunda prueba](covarianza.md#reproducción).
