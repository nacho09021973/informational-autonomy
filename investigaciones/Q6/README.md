# Q6 · Investigación de antecedentes y contraste matemático

29 de diciembre de 2026 · [Q6 original](../../Q6.md) · [Segunda prueba](covarianza.md) · [Código](verificar_covarianza.py) · [Salida](resultados.txt)

## Dictamen

**Prioridad abierta.** No he encontrado en los trabajos contrastados el
resultado conjunto de Q6. Sí he encontrado sus constantes exactas en
probabilidad clásica y antecedentes de los mecanismos de la prueba.
Además, la cota cuántica admite una derivación corta por covarianza.
El principal argumento contra una reivindicación fuerte de novedad es que
un lector puede obtenerla aplicando dos veces Cauchy–Schwarz y usando
una extracción estándar en un espacio de Hilbert.

La afirmación más precisa que cabe defender ahora es una extensión
matricial con las constantes clásicas y su aplicación a la discriminación
de dos dinámicas fijas en una cadena infinita, con un circuito que alcanza
la cota. Se mantienen separados los antecedentes y las deducciones de
este informe. El dictamen de Claude 5.6 sobre la [prueba inicial](../../revisiones/Q6/informe_opus.md)
no evaluó bibliografía ni esta segunda prueba. La [segunda revisión ciega](../../revisiones/Q6_covarianza/informe_opus.md)
fue favorable a la prueba por covarianza. El [contraste específico de prioridad](prioridad.md)
estudia su equivalencia con operadores de medida de Scott y la altura de una familia de matrices.

| Afirmación examinada | Resultado |
|---|---|
| Constante $2a(1-a)$ para la diferencia absoluta clásica | Conocida, incluso para media fijada. |
| Cotas superior e inferior con $n$ resultados | Conocidas en el caso conmutativo. |
| Identidad (1) de Q6 | No localicé la misma factorización. La desigualdad necesaria tras tomar esperanzas se obtiene de la covarianza usual. No reclamar un principio de incertidumbre nuevo. |
| Extensión para mediciones no conmutativas | No localicé (B) de la segunda prueba para mapas positivos unitales que preservan la traza. La deducción es elemental. |
| Idempotente, recurrencia y transporte en circuitos | Herramientas con antecedentes independientes. |
| Error óptimo $2^{-(m+1)}$ para toda región finita fija | No localicé un teorema con todos sus cuantificadores. La prioridad permanece sin establecer. |
| El aprendizaje interno depende de la preparación | La idea ya aparece explícitamente en otras teorías de observadores. |

## 1. Qué había demostrado la literatura clásica

En [Dubins y Pitman, 1980, pp. 219–220, teoremas 1 y 1*](https://link.springer.com/content/pdf/10.1007/BF00538887.pdf#page=1)
se consideran $n$ esperanzas condicionales de una variable entre cero y
uno con media $a$. Las σ-álgebras pueden ser distintas y no anidadas.
Los límites para la esperanza del máximo y del mínimo son, respectivamente,

$$
\frac{a(n-a)}{1+(n-2)a},\qquad
\frac{a^2}{1+(n-2)(1-a)}.
$$

El ejemplo 1 alcanza el primero. El segundo se obtiene por complemento.
Se han consultado los pasajes originales indexados de las pp. 219–220,
222 y 224, sin acceso continuo al PDF completo de Springer.
[Burdzy y Pitman, PDF p. 6, proposición 2.4 y corolario 2.5](https://arxiv.org/pdf/1903.07773#page=6)
confirman la constante superior y la formulación binaria
$E|X-Y|\le2a(1-a)$. Véase también la [deducción en arXiv:2007.08022, PDF p. 2](https://arxiv.org/pdf/2007.08022#page=2).
Por tanto el factor numérico de Q6 ya estaba determinado por un problema
clásico. La dificultad es conservarlo en presencia de coherencias.

[Kravchenko, PDF pp. 1 y 5](https://arxiv.org/pdf/2405.04375#page=5)
estudia funciones de dos probabilidades condicionales mediante geometría
de Hilbert y dualidad. [A Population’s Feasible Posterior Beliefs, PDF p. 13](https://arxiv.org/pdf/2202.01846#page=13)
estudia la polarización mediante varianzas. En Q6, la estimación de norma
2 por sí sola puede perder la constante. En efecto, dos proyecciones
ortogonales como operadores de Hilbert que fijan $I$ llevan $P-aI$ a la
esfera de diámetro $[0,P-aI]$, porque $\langle Ev,v-Ev\rangle=0$.
La distancia entre las imágenes es a lo sumo $\sqrt{a(1-a)}$. Esto basta
si $a=1/2$, pero con $a=1/4$ da $\sqrt3/4>3/8$. El ejemplo de un cúbit
en la [segunda prueba, §5](covarianza.md#5-por-qué-no-basta-acoplar-los-espectros)
descarta además una reducción clásica que conserve espectros y distancia.

## 2. Qué añade el problema matricial

Para matrices $F_i$ y traza normalizada, el análogo operacional de la
esperanza del máximo es

$$
\max_{M_i\ge0,\ \sum M_i=I}\sum_i\tau(M_iF_i)
=\min_{Y=Y^*,\ Y\ge F_i\ \forall i}\tau(Y).
$$

La igualdad se ve introduciendo $Y$ como multiplicador de la suma de
efectos. Hay factibilidad estricta con $M_i=I/n$ y $Y=cI$ suficientemente
grande. Para $F_i$ positivos, el segundo miembro coincide con el coste
de dominación de la función maximal no conmutativa en $L_1$, véase
[arXiv:2210.17201, PDF p. 2](https://arxiv.org/pdf/2210.17201#page=2).
Con matrices diagonales se elige el índice ganador en cada coordenada.
Sin conmutación ese argumento no está disponible.

**Antecedente que más reduce la novedad técnica.** La covarianza de dos
observables está controlada por sus varianzas. Véanse
[Schrödinger, traducción, PDF p. 4, ec. (9)](https://arxiv.org/pdf/quant-ph/9903100#page=4)
y la [formulación con matrices densidad, PDF pp. 1–2, ec. (1.2)](https://arxiv.org/pdf/1905.02014#page=1).
Para efectos, cada varianza es a lo sumo $u(1-u)$ con $u$ su media.
Aplicarla en los estados que resultan de diagonalizar una sola salida,
promediar y sumar sobre la medición da las dos constantes anteriores.
Se explicita la [derivación y su conexión con el cuadrado de Q6](covarianza.md).
La elección de esos estados y la suma son pasos de este informe.

**Diferencias con otros teoremas próximos.**

- [Junge, PDF pp. 1 y 3](https://arxiv.org/pdf/math/0206062#page=1) usa esperanzas condicionales crecientes. [Hong, Junge y Parcet, PDF p. 1](https://arxiv.org/pdf/1507.02707#page=1) explican la filtración y la dificultad del extremo $p=1$. Q6 admite dos leyes sin inclusión entre sus álgebras. Una cota de Doob para una filtración no establece (B).
- [Exclusión de estados, PDF p. 2, ec. (3)](https://arxiv.org/pdf/1306.4683#page=2) ya optimiza la suma con signo de mínimo. El dato adicional de (B) es la restricción a salidas $T_i^*T_i(P)$ del mismo efecto. Para tres o más resultados, excluir e identificar son problemas diferentes.
- [Renes, PDF p. 2, proposición 1](https://arxiv.org/pdf/1707.01114#page=2) controla la adivinación de etiquetas mediante divergencias. No he identificado allí la constante de (B) para mapas arbitrarios de esta forma.
- [The Quantum Agreement Theorem, PDF p. 1](https://arxiv.org/pdf/2511.21258#page=1) plantea dos observadores con mediciones locales y certeza común. En Q6 un lector decide entre dos evoluciones. No se presupone que los agentes conozcan las probabilidades del otro.

## 3. Qué añade la dinámica

El objeto exacto es el ínfimo sobre pares de reglas **fijas** y una
preparación común del **límite superior temporal** del error óptimo,
para una región **finita fija** que contiene los $m$ cúbits preparados.
El entorno está en el estado tracial producto y la lectura conjunta puede
adaptarse al tiempo. El orden de esas operaciones es parte del resultado.

| Original consultado | Contraste |
|---|---|
| [Recurrence and ergodicity in unital *-algebras, PDF p. 8, teorema 4.1](https://arxiv.org/pdf/math/0208082#page=8) | Retorno de una autocorrelación. No controla por sí solo todos los efectos de dos salidas en tiempos comunes. |
| [arXiv:1106.0287, PDF p. 2, teorema 1.2](https://arxiv.org/pdf/1106.0287#page=2) | La clausura de semigrupos en álgebras de operadores contiene, bajo las hipótesis allí indicadas, una proyección asociada a un ideal minimal. En Q6 el argumento de semigrupos es estándar y la segunda prueba lo evita. |
| [Duan, Feng y Ying, PDF p. 2, teorema 1](https://arxiv.org/pdf/quant-ph/0601150#page=2) | Discriminación perfecta de unitarias con operaciones intercaladas y número elegido de usos. Q6 no permite insertar esas operaciones. |
| [Burgarth y Maruyama, PDF p. 3, §III](https://arxiv.org/pdf/0903.0612#page=3) | Estimación de acoplamientos por preparación y tomografía en una región accesible. Una serie de experimentos tomográficos no se reduce a una lectura final. |
| [Autómata de Dirac, PDF pp. 8–9, ec. (26) y siguientes](https://arxiv.org/pdf/1212.2839#page=8) | Antecedente directo de discriminación de evoluciones con POVM binario. Compara dos modelos específicos optimizando el experimento, con otros recursos de entrada. |
| [Discriminación de mediciones, PDF p. 3, ecs. (4–5)](https://arxiv.org/pdf/1804.05856#page=3) | El canal entrega una etiqueta clásica de resultado. Un desfasaje sin esa etiqueta y una lectura conjunta posterior constituyen otro experimento. |
| [Gross, Nesme, Vogts y Werner, PDF p. 24, teorema 9](https://arxiv.org/pdf/0910.3675#page=24) | Índice del transporte y realización local con índice uno. El transporte compensado del circuito tiene un antecedente estructural. |
| [Chaos and thermalization in Clifford-Floquet dynamics, PDF pp. 1–3](https://arxiv.org/pdf/2601.00511#page=1) | Estudia termalización y mezcla para clases de dinámicas y estados. Q6 no exige mezcla y admite que una ley conserve intacto el registro. |

El vínculo entre el resultado matricial y un instante físico exige una
prueba. Los mapas auxiliares de la [segunda derivación, §3](covarianza.md#3-de-los-mapas-finitos-al-límite-superior-temporal-de-q6)
son promedios de potencias, mientras que el lector observa una potencia
única. Las diferencias de tiempos y la convergencia uniforme sobre efectos
en dimensión fija justifican el paso. La prueba inferior sólo usa invariancia
tracial, reversibilidad y aproximantes de soporte finito en el modelo dado.
La homogeneidad y el radio concreto son relevantes para verificar la
admisibilidad del ejemplo que alcanza la cota.

## 4. Qué se puede decir sobre observadores internos

[Computational universes, PDF pp. 8 y 12](https://arxiv.org/pdf/physics/0305048#page=12)
ya discute el observador inmerso en una dinámica reversible.
El antecedente conceptual más cercano localizado es
[Gonda, Fankhauser y De les Coves, PDF p. 8](https://arxiv.org/pdf/2608.25800#page=8).
Modelan explícitamente la información inicial disponible para aprender.
Su [teorema 3.10, PDF p. 18](https://arxiv.org/pdf/2608.25800#page=18)
limita las variables que se pueden predecir con preparación trivial en
su modelo. El objetivo es información sobre el objeto y sus variables.
Q6 mide el error de identificar la ley bajo dos hipótesis equiprobables.

En Q6 el registro es interno, pero la medición óptima se permite como
operación matemática. El teorema no demuestra que un agente autónomo
pueda construir esa medición, que la entropía determine el aprendizaje
general ni que la ventana pueda crecer con el tiempo. Tampoco establece
que mirar más sea inútil para cada par fijo.

## 5. Cómo se buscó y qué podría cambiar el dictamen

Búsqueda web y en texto completo de arXiv el 29 de diciembre de 2026.
Se siguieron también las referencias del expediente VI y Q5 y se comprobaron
los enunciados relevantes en originales. Las páginas de arXiv se cuentan
desde 1 en los PDF enlazados. Las páginas de Springer son las de la revista.
Se usaron, entre otras, estas combinaciones de términos:

| Vía | Términos de búsqueda en inglés |
|---|---|
| Probabilidad | `"A maximal inequality for skew fields"`, `"Dubins" "Pitman" "conditional expectations"`, `coherent distributions maximal spread`, `posterior beliefs polarization` |
| Operadores | `noncommutative maximal inequalities conditional expectations different subalgebras without filtration`, `trace distance pinching channel discrimination`, `covariance positive linear maps Grüss` |
| Información cuántica | `quantum state exclusion minimum error POVM`, `pretty good measurement recovery`, `quantum agreement theorem common prior`, `Lüders distinguishability observables` |
| Física | `quantum cellular automata discrimination local reduced states infinite temperature`, `embedded observers learn reversible dynamics`, `spin networks Hamiltonian identification local probe` |

No se hizo una revisión exhaustiva de todas las citas posteriores ni se
consultaron bases cerradas como MathSciNet. Los resultados negativos
están limitados al material localizado. La búsqueda de la fórmula literal
es insuficiente: también habría que reconocer un resultado equivalente
para la norma maximal de una familia de operadores $T_i^*T_i(P)$ o una
cota de exclusión/discriminación para esos estados. Un antecedente de
esa clase resolvería la parte matricial aunque no mencionase autómatas.

**Recomendación editorial.** Presentar primero el lema finito (A) y las
cotas (B), con el ejemplo que separa las marginales clásicas de las
salidas cuánticas. Después, presentar Q6 como aplicación dinámica y
conservar la factorización original como prueba alternativa. Antes de
alegar prioridad conviene una revisión especializada del enunciado
matricial y de su literatura. Ninguna de las dos pruebas requiere
suponer que quienes revisan el trabajo avalen su originalidad.
