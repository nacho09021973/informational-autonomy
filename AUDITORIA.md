# Estado de evidencia y siguiente decisión

Versión inicial · 25 de diciembre de 2026. Las pruebas analíticas son propuestas del autor y del asistente de investigación, pendientes de auditoría independiente. La publicación del cuaderno no implica revisión por pares ni prioridad.

## Inventario

| Tramo | Control realizado | Lo que queda fuera |
|---|---|---|
| Coordinación | Derivación de umbral, potencial y barrera | Invención de protocolos y tiempo de escape |
| I–III | Todas las máscaras de seis signos y las 16 preparaciones | Emergencia espontánea |
| IV-A/B | Islas 4×4 y toros 3×3 y 4×4 | Ruido continuo y clasificación de todos los ciclos |
| IV-C/D | 87.360 pares de anillos de signos y polarizaciones | Dinámica microscópica completa con máscaras |
| IV-E | 1.344 ejecuciones relacionales para cuatro patrones por asignación | Daño volumétrico y protección del bit durante el daño |
| IV-F/V | 262.144 combinaciones de signos y activaciones, 256 funciones binarias | Espectro completo y ruptura termodinámica |
| V-B/C | Cotas numéricas, 32.766 palabras y 4.024 composiciones | Optimalidad de constantes, reparación física simultánea |
| V-D | 711.808 posiciones con conos solapados | Una lectura final de tamaño fijo |
| V-E/F | 1.454 y 3.790 ensayos de historias, 131.070 palabras de contador | Los ensayos incluyen repeticiones y no miden probabilidades de cola |
| V-E/G | 66.282 pares de transiciones sobre A y B, 265.128 comprobaciones cortas y 1.590.768 ampliadas | Prueba estocástica y redes abiertas |

## Precauciones de reproducción

- La salida corresponde a una nueva ejecución. El código reúne ensayos que antes se ejecutaron por separado. Los tamaños y semillas se especifican en el programa.
- En la primera exploración del transporte se invirtió el convenio de paridad al contar signos negativos mediante separadores de texto. Se corrigió. Aquí se usa directamente el producto de signos y se comprueba el retorno tras una y dos vueltas.
- Los controles de V-D penalizan empates del contador para signo positivo y asignan error a la salida instantánea sin decisión. Los resultados para tiempos 8, 16, 32 y 64 son 653, 29, 0, 0 frente a 730, 376, 55, 0.
- En V-E/G se fija el estado inicial cero por renombrado. Enumerar las transiciones en dos letras es suficiente para el test de colisión, no para caracterizar todas las entradas.
- V-C y V-D son contratos distintos. Una marca espacial en V-C y un registro temporal en V-D son recursos explícitos. El resultado para la cadena de V-F necesita un puerto.
- El modelo de transporte de IV-E usa un tercer símbolo. La codificación binaria de IV-C no se traslada sin adaptación.
- Ninguna derivación supone acceso al operador interno de un modelo de lenguaje. La causalidad considerada se refiere a reglas explícitas de modelos clásicos.

## Auditoría adversarial prioritaria

Primera revisión, 26 de diciembre de 2026, realizada con un asistente de IA. No equivale a una auditoría independiente. Su código no está incluido en este repositorio.

1. **Historias de V-E/F.** Sin fallos en 40.000 historias con filas aleatorias dentro de los sucesos usados en la cota y datos arbitrarios fuera del cono. Pendiente de revisión humana.
2. **Regla modal de V-G.** Sin violaciones en cálculos exactos con anillos de 2 a 5 agentes y 2 a 4 estados. Se precisaron los supuestos: un solo mensaje inicial rompe la simetría y deja la cota sin efecto.
3. **Extensión a $Q$ clases.** Se precisó como partición preservada y se cubrieron los horizontes cortos. Sin fallos en 2.100 casos sobre grafos aleatorios con $d^Q\le16$.
4. **Lectura acumulada de V-D.** Las dos desigualdades de los contadores se cumplen en todas las entradas posibles del cono hasta $T=7$. Con conos independientes y ruido aproximado del 30 % y del 40 %, medido hasta $T=28$ y $T=52$, los incrementos de $-\ln P_{\rm err}$ crecen de forma compatible con $T^2$. La constante de la demostración es muy inferior a la observada, unas 30 veces en una estimación aproximada. Con ruido del 30 %, la cota demostrada no es informativa hasta $T$ del orden de mil. Por debajo, el apoyo es solo numérico.
5. **Simplificación de V-D.** Los contadores acoplados no son necesarios para la escala $e^{-cT^2}$. Basta desplazar el estado de cada fila hacia el lector y sumar los signos recibidos, como se describe en [Recuperación](RECUPERACION.md). La regla local coincidió con el cálculo directo en 61.480 comparaciones.
6. **Regla 184 con memoria.** Control reproducible en verificar.py desde la tabla 184. Hasta nueve pasos, en 349.524 configuraciones del cono, no se observaron violaciones de la decisión por máximos estrictamente desiguales. En 45.102 de esas configuraciones se cumplían las condiciones de signo constante y se comprobó toda la historia. Las 4.753 palabras de cambio con $3\le a<T\le100$ dieron las emisiones previstas. Se usa un valor de memoria sin inicializar hasta la primera escritura para exigir independencia de su valor inicial.

**Contraste bibliográfico de V-D, preliminar.** La mayoría bidimensional mediante autómatas finitos y la escala cuadrática del error no son nuevas por separado. Savage construye un autómata que decide la mayoría de una matriz $n\times m$ en tiempo $2(n+m)$, con fronteras señalizadas y lectura en una esquina. Con ruido independiente y la desigualdad de Hoeffding, de ahí se deduce un error $e^{-cT^2}$ para esa arquitectura. Bušić et al. clasifican la densidad en $\mathbb Z^2$ sin origen marcado mediante la regla de Toom, y en una dimensión usan partículas que se aniquilan y memoria del último evento.

La regla de Toom no alcanza la escala cuadrática. Si las $T+1$ celdas consecutivas de una fila que empiezan en el lector y siguen hacia su vecino consultado son erróneas, el lector sigue fallando en el paso $T$. Eso ocurre con probabilidad $\varepsilon^{T+1}$, luego su error no decae más rápido que una exponencial en $T$.

No se ha localizado un resultado con el contrato completo de V-D. Esto no acredita novedad, y la versión simplificada combina ingredientes con antecedentes conocidos.

Decisión provisional: mantener la cota V-G para anillos cerrados con configuración inicial simétrica. La extensión por clases sigue siendo candidata.

V-D se mantiene como derivación candidata. Los ejemplos que alcanzan el objetivo siguen dependiendo de ella.

### Segunda revisión con IA, 26 de diciembre de 2026

Claude informó de PASS matemático para la variante de dos cintas y su transferencia a V-E/G en c85512a. Reprodujo los tres recuentos del punto 6. Según su informe, amplió la búsqueda a 5.592.404 conos y 598.998 historias constantes hasta once pasos, y a 44.253 cambios hasta 300 pasos, sin contraejemplos. Estas ampliaciones son externas. No auditó V-B, V-C ni los contadores acoplados de V-D. La revisión no acredita prioridad ni sustituye una revisión humana.

Se corrigieron la atribución, el caso de anillo largo, la distinción entre sucesos de signo constante, la lectura de acarreos y las referencias a §2.4. El contrato de dos cintas sólo permite ver el bit de memoria. El orden óptimo en estados sigue abierto.

Siguiente prioridad: revisión humana de la reducción modal y de la compatibilidad de las historias en filas compartidas.

## Antecedentes para contraste

Selección inicial, sin revisión bibliográfica exhaustiva. Las fuentes motivan métodos o preguntas, no certifican los resultados propios.

- [OpenAI, A sonnet for another machine, §2.4](https://openai.com/index/surprising-agent-behavior-in-eim1/). Origen de la pregunta.
- [Ashery, Aiello y Baronchelli, convenciones en poblaciones de LLM](https://arxiv.org/abs/2410.08948).
- [Rosas et al., emergencia y desacoplamiento causal](https://arxiv.org/abs/2004.08220).
- [Chatterjee y Durrett, proceso de contacto con umbral](https://doi.org/10.1016/j.spa.2012.10.001).
- [Gács, Hilaire y Törmä, erosión de islas y regla de Toom](https://cs-web.bu.edu/faculty/gacs/papers/eroders-talk-BU-2017f.pdf).
- [Castelnovo y Chamon, orden topológico clásico](https://doi.org/10.1103/PhysRevB.76.174416).
- [Cox, coalescencia y consenso en el toro](https://www.stat.berkeley.edu/~aldous/260-FMIE/Papers/cox_1989.pdf). Comprobar diferencias de actualización antes de trasladar tiempos de consenso.
- [Savage, mayoría en una malla unidireccional, manuscrito de 1987](https://repository.lib.ncsu.edu/server/api/core/bitstreams/80607dda-6957-40fa-9c66-adcbff9f5a7d/content).
- [Bušić, Fatès, Mairesse y Marcovici, clasificación de densidad en retículos infinitos y árboles](https://arxiv.org/abs/1111.4582).
- [Análisis de funciones booleanas, base de paridades](https://assets.cambridge.org/97811070/38325/excerpt/9781107038325_excerpt.pdf).
- [Fukś, clasificación de densidad mediante dos reglas](https://doi.org/10.1103/PhysRevE.55.R2081).
- [Hellman, aprendizaje con memoria finita](https://www-ee.stanford.edu/~hellman/publications/01.pdf) y [Cover y Hellman, algoritmos deterministas y aleatorios](https://isl.stanford.edu/~cover/papers/paper020.pdf).
- [Itai y Rodeh, ruptura de simetría en redes distribuidas](https://research.ibm.com/publications/symmetry-breaking-in-distributed-networks).
- [Computación en redes anónimas y bits aleatorios, RANDOM 2025](https://drops.dagstuhl.de/storage/00lipics/lipics-vol353-approx-random2025/LIPIcs.APPROX-RANDOM.2025.41/LIPIcs.APPROX-RANDOM.2025.41.pdf).
