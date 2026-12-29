# E3 · ¿Qué geometría puede aprender un predictor?

Estudio exploratorio. [Revisión de e5fd5e0](../../../revisiones/E3/informe_opus.md) por Claude Opus 5.6. Las aclaraciones posteriores no han pasado otra revisión.

En E2 el investigador eligió un procedimiento de reconstrucción. Aquí programa
un predictor que cambia al equivocarse. La pregunta acotada es si sus estados
internos llegan a reproducir las transiciones del mundo sin recibir posiciones,
distancias ni una fórmula para inferir la red.

## Límite incluso con el número de lugares conocido

Considérense ocho lugares numerados módulo 8, inicio en 0, un sensor que lee
00110011 y dos acciones. A suma 1. En un mundo B resta 1 y en el otro suma 3.
Al olvidar orientación y multiplicidad, los vecinos son respectivamente
$x\pm1$ y $x\pm1,x\pm3$. El primero es un ciclo y el segundo un grafo
bipartito completo entre pares e impares. Sus grados son 2 y 4. Aquí grado
cuenta también aristas entrantes. En ambos hay dos acciones disponibles.

La proyección $p(x)=x\bmod 4$ conserva el sensor y transforma A y B en
sumar y restar 1 módulo 4 en ambos mundos. Por inducción, cualquier palabra
de acciones produce la misma historia sensorial. Si las acciones dependen de
la historia, basta acoplar la misma aleatoriedad del agente para mantener
idénticas ambas historias paso a paso. Con probabilidades previas iguales el
acierto al elegir entre ambos mundos es como máximo 1/2, incluso con memoria
ilimitada. Como comprobación, AB vuelve al origen en el ciclo y acaba en 4
en el segundo mundo. Ninguna continuación del experimento revela la diferencia.
Poder dejar una marca persistente y leerla al regresar rompería este ejemplo.

## Qué puede recuperar

Dos lugares son equivalentes si todas las palabras futuras, incluida la vacía,
dan la misma lectura final. Aplicar una acción conserva la equivalencia por
concatenación. Las clases forman por ello una red de transiciones bien definida,
el cociente observable.

Para una tabla predictiva fija y exacta, un estado interno alcanzado por dos
historias solo puede corresponder a lugares equivalentes, pues sus predicciones
futuras son idénticas. Hay pues una aplicación de los estados internos alcanzables
sobre las clases alcanzables que conserva sensor y acciones. Si el número de
estados disponibles coincide con el de clases alcanzables, es biyectiva. Esto demuestra
qué estructura tiene que reproducir un predictor exacto mínimo. La exactitud
por sí sola no acredita que el mundo físico sea mínimo.

## Experimento

Los dos mundos de entrenamiento empiezan en 0, tienen sensor 0011 y la acción
A lleva 0,1,2,3 a 1,2,3,0. B lleva esos lugares a 3,0,1,2 en C4 y a
1,3,0,2 en K4. Los nombres indican el grafo simple subyacente. En K4 pueden
coincidir los destinos de las dos acciones. En cada mundo y para cada acción,
los pares de lectura actual y siguiente son 00, 01, 10 y 11 una vez cada uno
al recorrer las cuatro posiciones. Las frecuencias de un paso con posición
uniforme coinciden. El par obtenido con A distingue los cuatro lugares, así
que hay cuatro clases. AB desde 0 ya distingue los mundos de entrenamiento.

El investigador proporciona cuatro estados internos, justo la capacidad mínima,
una tabla de 4 bits de salida y 16 de transición, acciones aleatorias, un
comparador y una regla de mutación. La tabla y el estado inicial son uniformes.
La tabla permite cualquier función, incluidas transiciones no inyectivas.

1. Predecir el bit actual a partir de q y compararlo con la lectura.
2. Actualizar q según la tabla previa y la acción. El mundo avanza por ese puerto.
3. Solo si hubo error, usar un sorteo uniforme entre 24 opciones. Las primeras
   20 invierten un bit de tabla. Las otras aplican XOR a q con 0, 1, 2 o 3.

El control parte de otra tabla y estado aleatorios, recibe las mismas acciones
y los mismos cambios en los mismos instantes, determinados por los errores del
primer agente. Su propio error carece de efecto. Bajo independencia ideal la
tabla final del control sigue siendo uniforme porque la máscara XOR acumulada
es independiente de su tabla inicial. Solo 24 de las $2^{20}$ tablas pueden ser
exactas para alguna alineación, una por renombramiento de los cuatro lugares.
El control mide el efecto de condicionar los cambios al propio error. No compara
eficiencia frente a otros algoritmos de búsqueda.

## Resultados al cabo de 2 097 152 pasos por ensayo

| Mundo | Predictores exactos | Controles exactos | Cambios individuales de transición que destruyen la exactitud |
|---|---:|---:|---:|
| C4 | 53/64 | 0/64 | 848/848 |
| K4 | 54/64 | 0/64 | 864/864 |

Semillas 41273 a 41336 en cada mundo, MT19937, control con desplazamiento
100000. Son 64 pares de ensayos con semillas compartidas entre mundos.
Se conserva el estado final incluso en los 21 fallos. El auditor
congela la tabla y recorre todos los pares alcanzables de posición y estado
interno desde el final. Comprueba así todas las continuaciones, sin intervenir
en el aprendizaje. Un segundo criterio verifica el isomorfismo siguiendo A.
Ambos se contrastan también sobre las $2^{20}$ tablas con posición y estado
iniciales 0, con seis tablas exactas por mundo. Python vuelve a comprobar los
predictores finales mediante las 24 permutaciones. Las alteraciones individuales
prueban pérdida de exactitud con la tabla congelada, sin medir recuperación.

Al dividir el total de errores por la suma de los tiempos del último error
(inclusive) se obtiene 0,505336 en C4 y 0,509642 en K4. El corte depende de
la trayectoria. Estos agregados no demuestran mejora gradual ni permiten
descartar mejoras transitorias. Una predicción constante falla la mitad de
las veces bajo posición uniforme.

La esperanza total de controles exactos bajo independencia ideal es como
máximo $128 × 24 / 2^{20} < 0,003$. El cero aporta poca evidencia adicional.
Cada acción de una tabla exacta permuta los estados. Cambiar un único destino
rompe la inyectividad, de modo que las lesiones comprueban el auditor.
El CSV original permite auditar el predictor. Para comprobar los estados
del control y repetir las lesiones hace falta volver a ejecutar el C++.

## Por qué la búsqueda termina en el modelo ideal

Con sorteos independientes y uniformes indefinidos, la exactitud es absorbente.
Desde cualquier configuración inexacta existe una palabra de longitud a lo
sumo 15 que lleva al primer desacuerdo, pues un camino mínimo en el producto
de 16 pares no repite pares. Hasta ese desacuerdo la tabla permanece fija.
La probabilidad de seguir esa palabra es al menos $2^{-15}$.

Fijemos para la prueba una tabla correcta. En cada desacuerdo hay probabilidad
al menos 1/24 de corregir un bit concreto que aún difiere de ella. Si la tabla
ya coincide, una de las cuatro máscaras alinea el estado siguiente con la
posición siguiente, cualquiera que sea la acción. Por tanto hay un camino
favorable de hasta 20 correcciones y una alineación, salvo absorción anterior.
En cada bloque de 336 pasos la probabilidad condicional de éxito es al menos
$c=(2^{-15}/24)^{21}$. La probabilidad de seguir sin éxito tras r bloques
es a lo sumo $(1-c)^r$. Esta prueba de convergencia casi segura no da un plazo
útil ni se aplica literalmente a un generador pseudoaleatorio finito.

## Alcance físico y antecedentes

El código simula una actualización lógica irreversible. Para un horizonte T
se puede conservar la historia con tres bits limpios por paso. Acumular por XOR
el error en un bit y el siguiente estado en dos, intercambiar estos dos con q,
aplicar la mutación controlada por el error y mover por la permutación elegida.
Cada operación se invierte en orden contrario. A los tres bits limpios se suman
las acciones y sorteos conservados (1 y 5 bits por paso en codificación fija,
sin contar el coste de generar los sorteos).
Esto exige preparación creciente y no constituye una realización autónoma
con el entorno tracial de E2.

La búsqueda puede recorrer más pasos que tablas posibles. Se han diseñado el
sensor, los puertos, la memoria y el objetivo predictivo. La búsqueda aleatoria fija el contenido
de la tabla cuando cesan definitivamente los errores. Quedan sin demostrar la aparición espontánea del observador y la
identificación de una geometría física única.

La relación entre predicción sensoriomotora y representación espacial ya figura
en [Laflaquière y Garcia Ortiz, p. 1](https://arxiv.org/pdf/1906.01401#page=1).
Para aprendizaje de autómatas de permutación mediante interacción véase
[Rivest y Schapire, p. 303](https://people.csail.mit.edu/rivest/pubs/RS93a.pdf#page=5).
No se reivindica prioridad.

## Reproducción desde esta carpeta

```bash
g++ -std=c++17 -Wall -Wextra -pedantic -O3 ensayo.cpp -o /tmp/e3-ia
/tmp/e3-ia | diff -u ensayos.csv -
python3 resumen.py | diff -u resultados.txt -
```
