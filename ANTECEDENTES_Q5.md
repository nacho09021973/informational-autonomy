# Q5 · Contraste de antecedentes

29 de diciembre de 2026. Búsqueda acotada. [Enunciado y prueba](CUANTICA.md#q5-error-óptimo-con-preparación-común).

**Dictamen.** Prioridad abierta. La desigualdad matricial se deduce de la
monotonía de la fidelidad. La recurrencia finita y el circuito de transporte
tienen antecedentes directos. En los resultados examinados no he localizado
la optimización completa que combina dos reglas fijas, preparación pura común
de dimensión $d$, entorno tracial, lectura del mismo registro sin intervención
intermedia y límite superior del error óptimo igual a $1/(2d)$ tras minimizar.
La combinación puede ser un corolario de técnicas conocidas. No hay base
para presentar un nuevo principio de recurrencia ni una ventaja cuántica.

## Segunda derivación del paso 1

Usamos la fidelidad sin cuadrar $F(X,Y)=\|\sqrt X\sqrt Y\|_1$.
Véanse [Uhlmann, PDF p. 7, ec. (32)](https://arxiv.org/pdf/1106.0979#page=7)
y la demostración para canales en
[Watrous, capítulo 3, PDF p. 33, teorema 3.27](https://cs.uwaterloo.ca/~watrous/TQI/TQI.3.pdf#page=33).

Para los tiempos finitos de Q5 tomemos una región común de dimensión $D$
que contenga todas las imágenes del álgebra del registro. El mapa
$\Phi(X)=(d/D)N^{-1}\sum_j\alpha^{n_j}(X)$ desde el registro a la
región es completamente positivo por ser una suma positiva de
$*$-homomorfismos. Preserva la traza ordinaria al convertir las trazas
normalizadas mediante $d/D$. Para $P,M$ proyectores de rango uno y
$A,B$ los promedios sin reescalar de Q5,

$$
\operatorname{Tr}(PM)=F(P,M)^2
\le F(\Phi(P),\Phi(M))^2
\le D\operatorname{Tr}(\Phi(P)\Phi(M))
=d^2\tau(AB).
$$

La segunda desigualdad aplica Cauchy–Schwarz a los $D$ valores singulares
de $\sqrt{\Phi(P)}\sqrt{\Phi(M)}$. Se recupera exactamente el factor
de Q5 y se extiende por linealidad a efectos. Esta deducción propia a partir
de un teorema conocido evita el complemento de Schur. Por sí sola sólo
controla promedios, sin producir los tiempos de lectura comunes.

## Otros antecedentes comprobados en los originales

| Fuente y localización en el PDF | Alcance frente a Q5 |
|---|---|
| [Recurrence and ergodicity in unital *-algebras, p. 8, teorema 4.1](https://arxiv.org/pdf/math/0208082#page=8) | Retornos relativamente densos de una autocorrelación. Aplicarlo a $P$ da un dato escalar. Dos conjuntos relativamente densos pueden ser disjuntos, como pares e impares. Tampoco se obtiene así la desigualdad matricial para todos los efectos. |
| [arXiv:1106.0287, p. 2, teorema 1.2](https://arxiv.org/pdf/1106.0287#page=2) | La clausura de un semigrupo bajo hipótesis de contractividad contiene una proyección asociada a un grupo compacto. Antecedente estructural para el paso 2. Q5 usa directamente diferencias de tiempos y promedios en Hilbert. |
| [Wallace, p. 4, teorema 6](https://arxiv.org/pdf/1306.3925#page=4) | Recurrencia uniforme en dimensión finita. Aplicada a la suma directa da el retorno simultáneo. La consecuencia para la discriminación es inmediata. |
| [Gross, Nesme, Vogts y Werner, p. 24, teorema 9 (3–4)](https://arxiv.org/pdf/0910.3675#page=24) | El desplazamiento de celdas de dimensión $q$ tiene índice $q$ y el índice de los circuitos locales es 1. Esta es la distinción correcta, más precisa que «distinto de 0» en el informe de IA. La pista opuesta cancela el índice. |
| [Duan, Feng y Ying, p. 2, teorema 1](https://arxiv.org/pdf/quant-ph/0601150#page=2) | Discriminación perfecta mediante operaciones intercaladas y una duración elegida. En Q5 las leyes se iteran sin controles del lector y el criterio incluye tiempos arbitrariamente tardíos. |
| [arXiv:1212.2839, pp. 1–2](https://arxiv.org/pdf/1212.2839#page=1) | Compara un autómata con la evolución de Dirac mediante discriminación de canales. Los recursos se parametrizan por partículas, momento, masa y duración. No aporta la optimización tracial de Q5. |

## Alcance de la búsqueda

Búsqueda web de originales en arXiv y textos académicos. Consultas en inglés
sobre «quantum cellular automata discrimination», «noncommutative Khintchine
recurrence», «Jacobs de Leeuw Glicksberg von Neumann algebra», «quantum
channel discrimination repeated application», «quantum fidelity monotonicity»
y «quantum recurrence theorem finite systems». Páginas numeradas desde 1
en cada PDF enlazado. Se contrastaron los enunciados relevantes, sin revisión
sistemática de todas las citas posteriores ni de la literatura sin indexar.
La revisión de Claude se limitó a la prueba inicial y no evaluó prioridad.
