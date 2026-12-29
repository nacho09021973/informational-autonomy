# E4 · Sincronización sin objetivo predictivo

Exploración local pendiente de revisión. Pregunta acotada a los dos mundos
de entrenamiento de [E3](../E3/README.md). ¿Puede una misma dinámica fija
adquirir una correspondencia estable con la posición desde cualquier inicio,
sin comparar predicciones, modificar la regla ni recibir recompensas?

## Criterio y resultado

La acción A suma 1 módulo 4. B lleva las posiciones 0,1,2,3 a 3,0,1,2 en C4
y a 1,3,0,2 en K4. El sensor y es la parte entera de x/2. Simultáneamente
a cada movimiento, la memoria de cuatro estados pasa de q a F(q,y,acción)
con el sensor anterior al movimiento. No se exige reversibilidad de F.

Para cada mundo M pedimos una biyección p entre posiciones y memorias.
La relación q=p(x) debe conservarse bajo ambas acciones y alcanzarse casi
seguramente desde cualquier par inicial bajo acciones independientes y
equiprobables. Es un criterio externo de sincronización. El sistema carece
de una señal que certifique haber llegado.

**Existen cuatro reglas comunes salvo renombrar la memoria. En todas, una
misma memoria corresponde a lecturas opuestas en los dos mundos.** Por tanto,
ningún lector fijo de q puede reproducir siquiera el bit presente en ambos.
En cambio, la pareja (q,y) distingue los ocho casos una vez sincronizada.

## Enumeración completa

Renombramos q para hacer p de C4 la identidad. Recorremos las 24 permutaciones
p de K4. Para cada mundo y cada movimiento u exigimos

    F(p(x), y(x), u) = p(M_u(x)).

Dos exigencias incompatibles en una misma entrada descartan la permutación.
Quedan cuatro, cada una con las 16 entradas de F fijadas. El programa también
enumeraría cualquier entrada libre. En las cuatro, la mitad alta de p(x)
en K4 corresponde a la mitad baja de x y viceversa. Como comprobación
algebraica, una lectura común exigiría que p preservase las dos mitades.
Entonces F en los estados alineados ya estaría fijada por C4 para los dos
mundos. En C4, AB es la identidad, mientras en K4 lleva 0 a 3. Ningún
renombramiento convierte una identidad en esa transformación.

Para cada regla y mundo se extiende el conjunto alineado por preimágenes
hasta estabilizarse. Si algún par queda fuera, nunca podrá entrar. Si todos
entran, cada par tiene un camino favorable de longitud acotada y probabilidad
positiva. Al haber finitos pares, el mínimo de esas probabilidades es positivo.
Repitiendo bloques se obtiene entrada casi segura. Una segunda búsqueda
encuentra para cada caso una palabra que alinea todos los pares simultáneamente.
La alineación es única por mundo para una regla sincronizante, pues desde
una alineación invariante no se puede salir y A recorre las cuatro posiciones.
Por ello el recuento normalizado no duplica reglas.

## Ejemplo comprobable

En C4 se obtiene q=x y en K4 se obtiene q=(x+2) módulo 4 tras sincronizar.

| q | 0,A | 0,B | 1,A | 1,B |
|---|---:|---:|---:|---:|
| 0 | 1 | 3 | 1 | 2 |
| 1 | 2 | 0 | 2 | 0 |
| 2 | 3 | 3 | 3 | 1 |
| 3 | 0 | 1 | 0 | 2 |

La palabra `BBBAABBBABBBBABBAAB` concatena una palabra para C4 con otra
para K4. Su aplicación directa funciona desde los 32 triples (mundo,x,q).
No se afirma minimalidad. Bajo acciones aleatorias, cada bloque independiente
de 19 acciones tiene probabilidad $2^{-19}$ de realizarla.

Después, el bit alto de q combinado mediante XOR con y da 0 en C4 y 1 en K4.
Este cálculo lo hace el auditor. La regla no emite una respuesta sobre el mundo.
Tampoco se deduce que toda trayectoria de acciones sincronice. Repetir A en
este ejemplo mantiene constante la diferencia entre memoria y posición.

## Qué se ha introducido

Se fijaron los mundos, el sensor, la capacidad y el criterio de selección.
La búsqueda externa utilizó ambas leyes para escoger las tablas. La dinámica
adquiere la alineación, pero la tabla ya contiene las transiciones necesarias.
El ejemplo prueba posibilidad de sincronización sin recompensa dentro del
sistema. Sigue abierta la aparición espontánea de una regla así y su uso
por el propio sistema. Además, la sincronización de memorias inicialmente
distintas a posición fija implica pérdida de información en la memoria local.

## Reproducción

Desde esta carpeta, con Python 3 y las aserciones habilitadas, ejecutar
`python3 verificar.py | diff -u resultados.txt -`.
