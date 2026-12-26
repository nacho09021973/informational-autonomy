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

1. Rehacer de forma independiente el conteo del cono vertical en V-E. Intentar que una trampa horizontal o un vecino omitido invalide una historia, especialmente durante la transición A→B.
2. Verificar los cuantificadores de la regla modal. Probar un anillo con mensajes en tránsito, distinguiendo memoria incluida en el estado de recursos adicionales.
3. Intentar refutar la extensión a Q clases. Precisar si se trata de equivalencia de vistas, partición estable o simetría de grafo. Auditar toda constante que pueda depender del tamaño.

La primera decisión es mantener o retirar la cota V-G para anillos cerrados. No promover la fórmula por clases a resultado general antes de esa revisión.

## Antecedentes para contraste

Selección inicial, sin revisión bibliográfica exhaustiva. Las fuentes motivan métodos o preguntas, no certifican los resultados propios.

- [OpenAI, A sonnet for another machine, `2.4](https://openai.com/index/surprising-agent-behavior-in-eim1/). Origen de la pregunta.
- [Ashery, Aiello y Baronchelli, convenciones en poblaciones de LLM](https://arxiv.org/abs/2410.08948).
- [Rosas et al., emergencia y desacoplamiento causal](https://arxiv.org/abs/2004.08220).
- [Chatterjee y Durrett, proceso de contacto con umbral](https://doi.org/10.1016/j.spa.2012.10.001).
- [Gács, Hilaire y Törmä, erosión de islas y regla de Toom](https://cs-web.bu.edu/faculty/gacs/papers/eroders-talk-BU-2017f.pdf).
- [Castelnovo y Chamon, orden topológico clásico](https://doi.org/10.1103/PhysRevB.76.174416).
- [Cox, coalescencia y consenso en el toro](https://www.stat.berkeley.edu/~aldous/260-FMIE/Papers/cox_1989.pdf). Comprobar diferencias de actualización antes de trasladar tiempos de consenso.
- [Análisis de funciones booleanas, base de paridades](https://assets.cambridge.org/97811070/38325/excerpt/9781107038325_excerpt.pdf).
- [Fukś, clasificación de densidad mediante dos reglas](https://doi.org/10.1103/PhysRevE.55.R2081).
- [Hellman, aprendizaje con memoria finita](https://www-ee.stanford.edu/~hellman/publications/01.pdf) y [Cover y Hellman, algoritmos deterministas y aleatorios](https://isl.stanford.edu/~cover/papers/paper020.pdf).
- [Itai y Rodeh, ruptura de simetría en redes distribuidas](https://research.ibm.com/publications/symmetry-breaking-in-distributed-networks).
- [Computación en redes anónimas y bits aleatorios, RANDOM 2025](https://drops.dagstuhl.de/storage/00lipics/lipics-vol353-approx-random2025/LIPIcs.APPROX-RANDOM.2025.41/LIPIcs.APPROX-RANDOM.2025.41.pdf).
