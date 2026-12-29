# E2 · Reconstrucción con preparación exclusivamente local

29 de diciembre de 2026. Resultado candidato. [Revisión conjunta de Claude Opus 5.6](../../../revisiones/E1_E2/informe_opus.md) sobre la [versión enviada](../../../revisiones/E1_E2/E2_README.md). Sin arbitraje humano.
[Modelo E1](../README.md) · [Código](verificar.py) · [Resultados](resultados.txt)

**Pregunta.** ¿Puede un registro de una celda recuperar la regla de transporte y
la geometría sin preparar el resto del universo? Sí, con error arbitrariamente
pequeño para una familia finita conocida si se permite ampliar la arquitectura
local. El protocolo emplea una sola lectura en un instante prefijado.

## 1. Qué identifica el lector

Fijamos una cota $B\ge5$ y las hipótesis de E1
$5\le N\le B$, $2\le k\le N-2$, $\gcd(k,N)=1$. Las celdas están
en un anillo de $N$ posiciones y los desplazamientos disponibles son
$\pm1,\pm k$. Los índices se definen usando la pista $+1$ y la orientación
local de los puertos. El par $(N,k)$ determina qué celdas son vecinas y
cómo se conectan dos capas temporales consecutivas. Se pide recuperar el
par etiquetado, incluso si al olvidar los puertos dos grafos son isomorfos.

El lector identifica las conexiones por las que viajan sus paquetes. Si
se quiere inferir el transporte de E1, se presupone que los paquetes usan
sus mismas aristas y puertos. Por ejemplo, con 37 celdas, si otras pistas
libres usan salto 6 y los paquetes usan salto 2, en ausencia de colisiones
se lee (37,2). Las cuatro pistas libres de E1 no forman parte del recuento
de E2. Además, (5,2) y (5,3) dan el mismo grafo completo sin etiquetas.
La salida distingue leyes etiquetadas incluso en ese caso.

La misma regla auxiliar funciona para todos los pares con la misma cota.
El observador no recibe $N$, $k$ ni coordenadas. Se preparan $m$ cúbits
en un estado puro común en el origen. Todo el resto, incluidos los factores
no preparados de esa celda, empieza en el estado tracial producto.
Se lee la misma interfaz local en un tiempo común. No se permiten
intervenciones ni lecturas intermedias externas.

**Control elemental del coste.** Sean $H$ las hipótesis equiprobables. Para cualquier
evolución unitaria bajo cada hipótesis, incluso si cambian las dimensiones
globales $D_i$, la matriz inicial satisface
$\rho_i\le 2^m I/D_i$. El orden se conserva al evolucionar y al tomar
la traza parcial. Por tanto en una interfaz común de dimensión $d$,
$\rho_i^{\rm loc}\le 2^m I/d$. Para una decisión con efectos $M_i$,

$$
p_{\rm acierto}=\frac1H\sum_i\mathrm{Tr}(M_i\rho_i^{\rm loc})
\le\frac{2^m}{Hd}\mathrm{Tr}\left(\sum_i M_i\right)
\le\frac{2^m}{H}.
$$

Se permite una salida de rechazo, contada como error. Error a lo sumo
$\delta$ para cada ley exige
$m\ge\lceil\log_2(H(1-\delta))\rceil$. Con $B=37$, $H=360$ y
$\delta=0.001$ se necesitan al menos 9 cúbits. Esto no establece que
9 basten. Con dimensión fija ya se tiene $p_{\rm acierto}\le d/H$ porque
cada estado es a lo sumo la identidad. El interés de contar la preparación
aquí es que $d$ puede crecer con $B$. Esta cuenta es un control de recursos,
sin pretensión de novedad. Toda ancilla pura usada como parte del registro
inicial se incluye en $m$. La medición y el reloj no pueden recibir
información lateral sobre la hipótesis.

## 2. Construcción interna

Elegimos una longitud de etiqueta $b\ge1$. Cada celda contiene una etiqueta
estacionaria de $b$ bits, un reloj y $T=4B+2$ posiciones de un circuito
cíclico. Cada posición contiene un paquete con cuatro acumuladores y
una respuesta. En el origen se preparan en cero **sólo** la etiqueta,
el reloj y el paquete de posición cero. Una celda es una marca si su
etiqueta entera vale cero. Los demás paquetes no se inicializan.

En cada paso todas las posiciones avanzan una posición módulo $T$. El
salto espacial de cada paquete depende de su posición anterior, de acuerdo
con esta tabla. Las consultas se hacen en el destino después de cada salto.

| Tramo | Pasos | Salto por paso | Operación en una marca |
|---|---:|---:|---|
| 1 | $B$ | $+1$ | Sumar $(1,j)$ a $(q,s)$ |
| 2 | $B$ | $-1$ | Ninguna |
| 3 | 1 | $+k$ | Ninguna |
| 4 | $B$ | $-1$ | Sumar $(1,j)$ a $(p,w)$ |
| 5 | $B$ | $+1$ | Ninguna |
| 6 | 1 | $-k$ | Ninguna |

En cada tramo de consulta, $j=1,\ldots,B$ es una constante de la
posición del circuito. No hace falta sincronizar los relojes de la red.
La permutación de posiciones y celdas es biyectiva. Las etiquetas sólo
controlan sumas modulares reversibles. No se condiciona la dinámica a la
presencia de un paquete vacío y los demás paquetes nunca se combinan con
el de interés. Ésta es la razón por la que se admite el fondo tracial.

Al terminar el último salto, cada paquete incorpora por XOR en su propio
registro de respuesta una función de sus acumuladores. El reloj local
avanza en uno módulo una potencia de dos mayor que $T$. El contrato fija la lectura en $T$. El reloj del origen muestra entonces $T$, pero no controla ninguna puerta y se puede omitir. El recorrido total tiene desplazamiento
cero, de modo que el paquete preparado ha regresado a su posición inicial
en el origen. La respuesta se calcula dentro del universo y sale del origen con el paquete en el paso $T+1$. La inversión
deshace el XOR, las sumas y los transportes en orden inverso.
La extensión lineal de la permutación sobre la base computacional es
unitaria, homogénea, de radio uno en el grafo de E1. No se necesita
entrelazamiento. Las operaciones locales pueden depender de $B$ y $b$.

### Decodificación y probabilidad exacta

Si sólo está marcado el origen, el primer recorrido detecta los múltiplos de
$N$. El otro detecta los índices $j\equiv k\pmod N$ en $[1,B]$. Así

$$
q=\lfloor B/N\rfloor,\quad s=Nq(q+1)/2,\qquad
p=1+\lfloor(B-k)/N\rfloor,\quad w=pk+Np(p-1)/2.
$$

Ambas cuentas son positivas. La función local calcula

$$
\widehat N=\frac{2s}{q(q+1)},\qquad
\widehat k=\frac{w-\widehat N p(p-1)/2}{p}.
$$

Exige integridad, admisibilidad del par y las dos identidades de conteo
para el par candidato. Rechaza con cero si fallan y en caso contrario
escribe $(B+1)\widehat N+\widehat k$. Si hay cualquier marca adicional,
la primera pasada la visita al menos una vez porque $B\ge N$. Entonces
$q>\lfloor B/N\rfloor$ y las validaciones excluyen el par correcto.
La lectura es correcta si y sólo si no hay otra marca.

Los $N-1$ registros de etiqueta exteriores son independientes y cada uno
da la marca con probabilidad $2^{-b}$. Por tanto el error de **este**
decodificador, incluidos los rechazos, es

$$
\boxed{p_{\rm err}(N,k)=1-(1-2^{-b})^{N-1}\le(B-1)2^{-b}.}
$$

Basta elegir $b=\lceil\log_2((B-1)/\delta)\rceil$ para $0<\delta<1$.
La independencia usada aquí es entre celdas distintas. Al visitar otra
vez la misma celda se lee exactamente la misma etiqueta.

### Recursos que se pagan

Escribimos $c=\lceil\log_2(B+1)\rceil$,
$s_0=\lceil\log_2(1+B(B+1)/2)\rceil$,
$r=\lceil\log_2((B+1)^2)\rceil$ y $l=\lceil\log_2(T+1)\rceil$.
Un paquete ocupa $D=2(c+s_0)+r$ bits. Las capacidades impiden
desbordamientos en el paquete preparado. La suma modular sigue definida
para todos los valores de entrada en los restantes.

| Recurso | Expresión | $B=37$, $b=16$ |
|---|---|---:|
| Tiempo hasta la lectura | $4B+2$ | 150 |
| Bits en un paquete | $D$ | 43 |
| Bits preparados, todos en el origen | $b+D+l$ | 67 |
| Bits físicos por celda | $b+TD+l$ | 6474 |
| Error máximo | $1-(1-2^{-b})^{B-1}$ | 0,054917 % |

En este ejemplo se cuentan 8 bits preparados de reloj. Si se omite,
quedan 59 bits preparados y 6466 por celda. La fórmula con $N=B$ da el
máximo para $B=37$. En general hay que usar el mayor tamaño admisible
hasta $B$ (por ejemplo, para $B=6$ es 5).

Para error fijo se preparan $O(\log B)$ bits y la cota inferior también
crece al menos como $\log B$ porque hay al menos un salto para cada
$N$ impar entre 5 y $B$ (el salto 2). El coste físico por celda del
ejemplo es $O(B\log B)$ para error fijo. No se ha construido una sola
regla de alfabeto fijo que funcione para todos los tamaños.
El programa de las pistas contiene conocimiento previo de la familia,
pero ninguna tabla de la geometría verdadera.

## 3. Contrastes adversariales

**Colisión concreta.** Para $B=10$, la red $(10,3)$ con etiquetas de un
bit y ceros únicamente en 0 y 5 produce exactamente $(2,15,2,11)$.
La red $(5,3)$ marcada sólo en el origen produce el mismo registro.
Ambas dan como resultado $(5,3)$. No todos los errores son rechazos. Incluso una marca extra sin periodicidad
produce ese registro para $(8,5)$ con marcas en 0 y 7. Las dos consultas
registran respectivamente los pasos 7 y 8, y los pasos 5 y 6.

**Obstáculo clásico más general.** En una familia de permutaciones de
configuraciones clásicas con un mismo alfabeto finito de tamaño $L$,
supóngase que la regla sobre configuraciones espacialmente constantes es
la misma para dos leyes del mismo tamaño y conserva dicha uniformidad.
Esto ocurre aquí porque sólo cambian los destinos de las traslaciones.
Condicionada a la letra inicial del origen, la probabilidad de que todas
las demás letras la igualen es $L^{1-N}$ en el fondo tracial diagonal.
En ese evento las dos historias locales son idénticas. Para esas dos
hipótesis equiprobables y lectura pasiva del origen, el error de cualquier
decisión es como mínimo $L^{1-N}/2$ si la preparación local es diagonal
y común. Esto impide error cero bajo esas hipótesis, sin demostrar la
optimalidad de la tasa de colisiones ni cubrir preparaciones coherentes
generales.

**Relación con E1 y Q6.** El transporte libre de E1a sigue siendo
indistinguible para el lector de una celda. La nueva regla permite que
las dos pistas consulten la misma etiqueta en cada lugar. El reagrupamiento
de pistas que fijaba el puerto ya no preserva esa interacción. Frente a
E1b, se elimina la preparación en blanco de la red, pero se conserva una
arquitectura auxiliar distribuida. Q6 fija la regla en el tiempo y estudia
el límite superior del error en una cadena infinita. E2 usa una familia
finita y un instante concreto. La respuesta no queda garantizada para
siempre.

## 4. Controles reproducibles

Desde la raíz, Python 3.9 o posterior con aserciones activas:

```bash
set -eo pipefail
python investigaciones/estructura/E2/verificar.py | diff -u investigaciones/estructura/E2/resultados.txt -
```

El primer control compara paso a paso la trayectoria relevante con una
cuenta por clases de residuos y reconstruye los 360 pares hasta $B=37$
sin colisiones. El segundo enumera 2592 combinaciones de hipótesis y
etiquetas para $B=10$, $b=1$. Comprueba la equivalencia entre éxito y
marca única. La simulación de todas las fases con paquetes de fondo
aleatorios invierte las trayectorias para los dos ejemplos de 37 celdas
y dos configuraciones de etiquetas por hipótesis hasta 10 celdas.
Las etiquetas son estacionarias y basta simular el reloj del origen,
pues los demás no controlan ninguna puerta. Semilla 41272.
Los controles finitos no establecen prioridad ni sustituyen la prueba.
