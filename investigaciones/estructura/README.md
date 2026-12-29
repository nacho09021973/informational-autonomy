# E1 · Qué geometría puede reconstruir un registro interno

29 de diciembre de 2026. Dos proposiciones candidatas. [Revisión conjunta de Claude Opus 5.6](../../revisiones/E1_E2/informe_opus.md) sobre la [versión enviada](../../revisiones/E1_E2/E1_README.md). Sin arbitraje humano.
[Programa](verificar.py) · [Salida](resultados.txt) · [Contrato anterior](../../Q6.md).

**Pregunta.** ¿Pueden los registros de una parte de un universo reversible
determinar a la vez su dinámica y qué grados de libertad comparten un lugar?
Hay que especificar qué puede hacer esa parte y qué diferencias cuentan como
físicas. Aquí la geometría es el grafo mínimo de influencias de un paso entre
celdas y su repetición en el tiempo discreto. No se presupone una métrica
continua, ni se afirma reconstruir una geometría lorentziana.

**Resultado.** Una celda con control local completo puede visitar mediante
sus señales todos los factores de la red y aun así ignorar cómo se agrupan
en celdas. En una extensión que permite instalar un reflector, un registro
interno reconstruye el tamaño de la red y la regla de transporte en una
familia concreta. El precio incluye memoria, sincronización y preparación
distribuida. Las dos afirmaciones corresponden a recursos distintos.

## 1. Qué se mantiene fijo

En $N$ celdas numeradas para el análisis por $x\in\mathbb Z/N\mathbb Z$
hay cuatro pistas de cúbits, identificables en el laboratorio de origen.
Una evolución traslada el contenido de cada pista por su salto

$$
(A_+,A_-,B_+,B_-)\quad\longmapsto\quad(+1,-1,+k,-k).
$$

Esto significa que el factor $(x,j)$ va a $(x+s_j,j)$.
Tomamos $N\ge5$, $2\le k\le N-2$ y $\gcd(k,N)=1$. No se mezclan las
pistas durante el transporte. La regla es homogénea, reversible y unitaria.
El lector conoce la familia y los nombres locales de las pistas. Desconoce
$k$ y no recibe un mapa. La etiqueta 0 designa su posición.

Definimos una arista si cambiar una entrada de la primera celda puede
cambiar una salida de la segunda al paso siguiente. En este ejemplo las
aristas son recíprocas y el grafo simple $G_{N,k}$ tiene vecinos
$x\pm1,x\pm k$. No se añaden aristas inactivas. La regla tiene radio uno
en ese grafo. En el anillo auxiliar de salto uno, su radio depende de $k$.

Se identifican descripciones que sólo renombran celdas y cambian bases
dentro de ellas preservando la interfaz. Tales cambios preservan el grafo
de influencias. Si se permite reagrupar arbitrariamente factores de celdas
diferentes, cambia la pregunta. Precisamente esa libertad causa la ambigüedad.

## 2. Una sola celda no identifica la estructura

**Proposición E1a.** Para el mismo $N$, cualesquiera dos saltos admisibles
$k,h$ dan las mismas estadísticas para todo protocolo finito en el origen.
El entorno inicial puede estar en el producto tracial o completamente en
ceros. Se permiten ancillas locales, operaciones coherentes, mediciones
adaptativas y memoria. No hay actuadores en otras celdas.

**Prueba.** La permutación $W$ deja las dos pistas $A$ intactas y lleva
cada factor $(x,B_\pm)$ a $(hk^{-1}x,B_\pm)$, con inversa modular.
Fija punto por punto el álgebra completa del origen y satisface

$$
WU_k=U_h W,
$$

pues $hk^{-1}(x\pm k)=hk^{-1}x\pm h$. Los estados iniciales especificados
coinciden bajo esta permutación, incluso si el origen comparte entrelazamiento
con una memoria local. Extendemos $W$ por la identidad en esa memoria.
Cada rama de un instrumento en el origen conmuta con la conjugación por
$W$. Por inducción, tras la misma historia las matrices sin normalizar de
cada rama siguen conjugadas, y sus trazas coinciden. Esto da igualdad de la
distribución conjunta de cualquier registro permitido. Con dos hipótesis
equiprobables, el error óptimo es $1/2$ para cualquier duración. La prueba
también cubre un controlador autónomo que sólo actúa en el origen.

Cada salto es invertible módulo $N$, por lo que toda pista recorre todas
las celdas exactamente una vez por periodo. Cada factor inicial llega al
lector y cada pista lanzada desde el lector retorna tras $N$ pasos.
Esto excluye la explicación por un sector que nunca llega al origen.
Falta información sobre la coincidencia espacial de pistas distintas.
$W$ es una equivalencia global de las dinámicas como operadores abstractos.
La diferencia identificable en principio es la estructura local conjunta.

### Dos geometrías verificables

Para $N=37$, las reglas $k=2$ y $k=6$ cumplen las hipótesis.

| Invariante | Salto 2 | Salto 6 |
|---|---:|---:|
| Grado | 4 | 4 |
| Periodo de cada pista | 37 | 37 |
| Triángulos que contienen el origen | 3 | 0 |
| Celdas a distancia a lo sumo 2 | 9 | 13 |
| Destinos de caminos de exactamente 3 pasos | 13 | 16 |

Para el salto 2, entre los vecinos $-2,-1,1,2$ hay tres pares adyacentes.
Para el salto 6 ninguna diferencia entre vecinos es un salto admisible.
Incluso en el grafo dirigido por capas $(x,t)\to(x+s_j,t+1)$, la tercera
capa distingue las redes. Las sumas de tres saltos llenan $[-6,6]$ para
$k=2$. Para $k=6$ son $u+6v$ con $|u|+|v|$ igual a 1 o 3. Hay 16 pares
y no hay colisiones módulo 37, pues una relación no nula tiene longitud
al menos 7. Esta cuenta permite reenviar una señal por otra pista en una
celda intermedia. **Sin reenvíos**, la evolución libre desde una celda
sólo llega a los cuatro destinos $3s_j$ en el tercer paso en ambos casos.

La diferencia se extiende a escalas arbitrariamente grandes. Sea $L\ge6$
par y $N=L^2+1$. Compárense los saltos 2 y $L$. Para $2r\le L$ las bolas
de radio $r$ tienen tamaños respectivos

$$
4r+1,\qquad 1+2r(r+1).
$$

En el primer grafo se alcanzan todos los enteros entre $-2r$ y $2r$ sin
envolver. En el segundo, el rombo $|u|+|v|\le r$ se proyecta por
$(u,v)\mapsto u+Lv$. Una colisión daría una diferencia no nula de norma
1 a lo sumo $L$, con $|\Delta u+L\Delta v|\le L^2<N$ y por tanto suma
cero. La menor relación entera no nula de suma cero tiene norma $L+1$.
Así se obtiene crecimiento lineal y cuadrático hasta radios que divergen.
Son familias finitas. No se asigna dimensión continua a un grafo finito.

## 3. Reconstrucción autónoma con un reflector generado desde el origen

**Proposición E1b.** Conocida una cota $B\ge N$, existe una extensión
local, homogénea y reversible que genera una marca desde el origen y deja
escrito allí el par $(N,k)$ al paso $T=2B$. Las operaciones adicionales
son las mismas para todas las hipótesis. No se facilita al decodificador
la coordenada de otra celda.

**Preparación.** Las cuatro pistas y los auxiliares de todas las celdas
se preparan en cero salvo tres unos en el origen, en $A_+$, $B_+$ y el
primer lugar de un lanzador. La red en blanco es un recurso extenso.
La señal de salida se almacena en un registro de la propia cadena.

**Un paso de la regla.** En todas las celdas se ejecutan las mismas etapas.

1. Se transportan las cuatro pistas. En el lanzador de $T+1$ bits se
   desplaza sólo el bit de índice 0 por la misma arista que $A_+$ y luego
   se rotan localmente sus índices en una unidad hacia arriba.
2. Si algún bit de índice 1 a $T$ del lanzador vale uno, se intercambian
   los sentidos $+$ y $-$ en cada par de pistas. Desde el paso 1 hasta
   el $T$ incluido, el único reflector ocupa la celda alcanzada por $A_+$
   en su primer paso. El pulso de $A_+$ ya se refleja al llegar allí.
3. Dos cintas circulares de $T$ bits rotan una posición y reciben por XOR
   los valores de $A_+$ y $B_-$ en el bit 0. Un reloj local avanza módulo
   $T+1$. Al llegar a $T$ se combina por XOR con la respuesta un código
   calculado a partir de las cintas.

Cada operación es una permutación, incluso fuera de la preparación
indicada. La inversión deshace la escritura, el reloj, las cintas, la
reflexión y el transporte en orden contrario. La extensión lineal es
unitaria. El cálculo local puede definirse por tabla finita dependiente
de $B$, sin restricción de complejidad de puertas dentro de la celda.

**Decodificación.** Sea $r$ el único entero de 1 a $N-1$ con
$rk\equiv1\pmod N$. En el origen el primer uno leído después del transporte
en $B_-$ llega en $q=2r$. El de $A_+$ llega en $p=2N$. En efecto, el
pulso $A_+$ se refleja en el paso 1, cruza el origen en sentido negativo
en el 2, vuelve al reflector tras otros $N-1$ pasos, y tarda $N-1$ más
en cruzar el origen en sentido positivo. Ninguna cinta ha sobrescrito
su primera muestra en el instante $T$. La regla local calcula

$$
N=p/2,\qquad k=(q/2)^{-1}\pmod{p/2}.
$$

El programa escribe $N(B+1)+k$ y usa cero si fallan sus comprobaciones aritméticas. Fuera de las trayectorias previstas no valida todas las restricciones de la familia.
Para las dos redes de 37 celdas los pares $(p,q)$ son $(74,38)$ y
$(74,62)$. A partir del par decodificado se reconstruyen todas las
aristas espaciales y temporales de esta familia usando la órbita de
$A_+$ como coordenada y el origen como referencia. Las etiquetas locales
fijan una orientación. En una versión sin esas etiquetas habría que
identificar también las simetrías correspondientes.

El procedimiento produce una respuesta en un instante indicado por un
reloj interno. No promete un registro eterno. Además de los cuatro cúbits
de transporte se han usado por celda $T+1$ bits de lanzador, $2T$ bits
de cintas, un reloj de $T+1$ estados y una respuesta binaria de capacidad
al menos $(B+1)^2$ valores. El tamaño local depende de $B$.

## 4. Interpretación y límites

Para la preparación y la lectura en la base computacional de E1b, la comparación puede hacerse con las mismas cintas y relojes manteniendo
el lanzador en cero y sin acceso para activarlo. Los dos registros sólo
siguen sus respectivas pistas y la respuesta no retroactúa sobre ellas.
La puerta que combina ambas cintas impide trasladar directamente a esta extensión la prueba de E1a para instrumentos coherentes. En ese protocolo los pulsos positivos vuelven cada $N$ pasos y no hay
retornos negativos. La distinción aparece al permitir una operación remota
que depende de que las dos pistas pasen por el mismo lugar. Si se permite
activar el lanzador, ya no vale la restricción de E1a a operaciones
exclusivamente locales en el origen.

La clasificación de ambos universos depende de qué se tiene por observable.
Si todo reagrupamiento global que fija el puerto se considera un cambio
de descripción, E1a caracteriza una equivalencia operacional. Si el acoplamiento
local entre pistas es físicamente posible, E1b muestra cómo contrastar esa
agrupación. Ambas proposiciones presuponen una arquitectura, una secuencia
de pasos y una preparación. No deducen de la nada el espacio, el tiempo,
la selección de observables ni la aparición espontánea del laboratorio.

En particular, E1b no supera la cota de Q6. Cambian la preparación, el
tamaño de la red y el criterio temporal. El reloj y las cintas requieren
inicialización. Queda abierta la cuestión de cuánto de esa preparación
distribuida se puede sustituir por recursos exclusivamente locales.

[E2](E2/README.md) aborda esta cuestión con error controlado y una arquitectura auxiliar que depende de la cota de tamaño.

## 5. Antecedentes y verificación

[Bender, Fernández, Ron, Sahai y Vadhan, 2002, p. 1](https://www3.cs.stonybrook.edu/~bender/pub/pebble.pdf#page=1)
ya estudian mapas de grafos dirigidos anónimos con puertos numerados,
una cota de tamaño y una marca móvil. La idea de usar una marca para
cartografiar tiene antecedentes. Aquí el reflector forma parte de una
regla reversible autónoma especializada a dos generadores circulantes.
No se reivindica prioridad. La cuestión sobre asignación de observables
procede de la lectura de Stoica, 2612.41271v1.pdf, pp. 9–13 y 18–19.
El contraste operacional no presupone su interpretación de la consciencia.

Desde la raíz, con Python 3.9 o posterior y aserciones activas:

```bash
python investigaciones/estructura/verificar.py | diff -u investigaciones/estructura/resultados.txt -
```

El control recorre todos los saltos admisibles de 5 a 37 celdas, con
la misma cota 37. Verifica la conjugación cable a cable para 2888 pares,
simula las 360 reconstrucciones, invierte cada trayectoria y prueba la
inversión en ambos sentidos sobre configuraciones adicionales con semilla
41271. Comprueba los invariantes por enumeración directa. La igualdad
para instrumentos cuánticos arbitrarios se justifica en la demostración,
no se infiere de las simulaciones.
