<!-- Procedencia (escrita por ~/herramientas/revision/revision_ciega.sh @ 4a4fccaecc259da07956a30c50ea620f7e21ebd9; lo que sigue a la cabecera es la respuesta sin editar)
script sha256 0bd5b169c5a1662e022af9b3d1a8d816f1dae50a2c2b6a347aa3b19c89bb14e0; biblioteca sha256 af8f09a6b0e93f91a9b34ccbeba6ef48360e8cd5c6971616365fbd9c0528d51c
estado: COMPLETED; salida: 0; motivo de fin: cli_exit_0 (estado operativo, no validación del contenido)
modelo: claude-opus-5-6, esfuerzo: high, vía: claude -p sellado (2.1.358 (Claude Code))
opus.json sha256 493c461e28174c559761f29b1395762a035de02a47d7266750d5f96b7b59d881
inicio: 2026-12-29T11:35:27Z  fin: 2026-12-29T11:39:04Z
documento: /home/ignac/informational-autonomy/revisiones/E1_E2/E1_README.md ; último commit observado: sin versionar ; sha256 de la copia enviada 8d876e5d557443801552e19fcb13cfe42fb5da9b494b974a9248467b53be882b
documento: /home/ignac/informational-autonomy/revisiones/E1_E2/E2_README.md ; último commit observado: sin versionar ; sha256 de la copia enviada 4b298924d37bef701148b1902483c5870ba67cb436c85731f55f1fd345c6fac6
documento: /home/ignac/informational-autonomy/revisiones/E1_E2/E1_verificar.py ; último commit observado: sin versionar ; sha256 de la copia enviada c46fef2ed1708a0bc3d45ba5b468b8c35d5a4d5af0d86186dfaa7c41242c7864
documento: /home/ignac/informational-autonomy/revisiones/E1_E2/E2_verificar.py ; último commit observado: sin versionar ; sha256 de la copia enviada e6309f85e4a648666126d4290d69e097b1af3df578a06598d3eb41e3e86156db
documento: /home/ignac/informational-autonomy/revisiones/E1_E2/E1_resultados.txt ; último commit observado: sin versionar ; sha256 de la copia enviada 7092eb707dde0f4e5c065a99ab35defe30e5f52ac7fa6ed78835f64080ddc7d0
documento: /home/ignac/informational-autonomy/revisiones/E1_E2/E2_resultados.txt ; último commit observado: sin versionar ; sha256 de la copia enviada 31b6abeea390d1841b3bd656d3ec7defc5c3ea52e9854455c84819aa0e5d86b2
entrada_opus.txt sha256 15c05ebc1c9a7e53c6f43abb2b8741d53c6c6715d00c03f19483645cc6f4b518
respuesta sha256 5aa64ca9361ee4c62abd7dfa7d4fe60d71fa6eaea76dfac366920c78cb4d8e6f
-->

# Dictamen adversarial conjunto E1 + E2

**No encuentro ningún contraejemplo a E1a, E1b, la cota general, la construcción E2 ni el obstáculo clásico, leídos con sus hipótesis literales.** Sí es refutable la lectura fuerte, «la arquitectura reconstruye la geometría del universo sin más». Se identifica el parámetro etiquetado $(N,k)$ de una familia suministrada, siempre que las puertas auxiliares sean locales en las celdas y usen las mismas aristas. No hay circularidad en sentido estricto. Las operaciones permitidas cambian entre resultados, y los textos lo declaran.

No he ejecutado nada. Lo relativo a los programas procede de inspección y recálculo manual. Q6 no figura en el material, así que no dictamino las comparaciones con Q6.

## 1. Qué se identifica

| Categoría | E1b | E2 |
|---|---|---|
| Desconocido | $(N,k)$ | $(N,k)$ |
| Estructura previa | Familia circulante de dos generadores, cota $B$, puertos nombrados y orientados, homogeneidad | La misma |
| Hardware independiente de $(N,k)$ | Lanzador, espejo, cintas, reloj, decodificador, dependientes de $B$ | $T$ paquetes por celda, etiquetas, tabla de fases, dependientes de $B$ y $b$ |
| Preparación | Red entera en blanco, relojes sincronizados y tres unos | 67 bits en el origen ($B=37$, $b=16$), resto tracial |
| Dónde entra $k$ | Sólo en el transporte | Sólo en el transporte |

**Circularidad.** No la hay. `descifrar` recibe sólo las cintas y $T$, y `respuesta` sólo $B$ y los cuatro acumuladores. `puerta` ignora el salto. En los simuladores, $k$ interviene como ley física. La tabla de E2 contiene la instrucción «usar el puerto $+k$», no el valor de $k$. Con las 360 hipótesis equiprobables se aprenden como mucho $\log_2 360\approx 8{,}49$ bits. El resto de la geometría procede de la familia.

**Tres contraejemplos a la lectura fuerte** (no a las proposiciones):

1. **Etiqueta no es grafo.** Las leyes $(5,2)$ y $(5,3)$ tienen ambas grafo $K_5$, y el lector las distingue.
   - Para todo $N\le 10$ admisible, el grafo simple sin etiquetas depende sólo de $N$. En 5, 8 y 10 los saltos coinciden salvo signo. En 7 y 9 los relaciona un multiplicador.
   - El primer tamaño con dos grafos no isomorfos es $N=11$: el salto 2 da 3 triángulos por vértice y el salto 3 da 0.
   - Con $B=10$ hay 14 hipótesis etiquetadas y sólo 5 grafos.
2. **E1b depende de que el reflector sea local.** Al conjugar por $W$ toda la dinámica extendida, moviendo sólo las pistas $B$, resulta un transporte de salto $h$ con un espejo que actúa sobre $A$ y $B$ en celdas distintas. La lectura del origen sigue siendo $k$. Se mide la alineación de las pistas respecto del acoplamiento declarado local.
3. **E2 lee el cableado de su propio portador.** Las cuatro pistas libres de E1 no aparecen en la regla de E2 ni en sus 6474 bits por celda.
   - En $U_6\otimes V^{\rm aux}_{2}$ con $N=37$, el registro da $(37,2)$ aunque las pistas libres salten 6.
   - Sólo la hipótesis de que ambos sistemas comparten $k$ excluye ese caso.
   - Dentro de la regla de E2, el grafo leído sí es su grafo de influencias, salvo bucles, porque en cada paso se usan los cuatro saltos.

## 2. Dictamen por proposición

### E1a: correcta
- **Entrelazador.** $W$ fija el origen, y $hk^{-1}(x\pm k)=hk^{-1}x\pm h$ da $WU_k=U_hW$.
- **Instrumentos adaptativos.** Cada operador de Kraus actúa sobre origen y memoria, luego conmuta con $W\otimes I$. La inducción sobre ramas sin normalizar cubre adaptatividad, coherencia y entrelazamiento con memoria local. El error $1/2$ es exacto.
- **Dominio.** Requiere un fondo invariante bajo $W$. Contraejemplo a su ampliación con $N=5$: un fondo con unos en $(1,A_-)$ y $(1,B_-)$. El primero llega en el paso 1. El segundo llega en el paso 3 si $k=2$ y en el 2 si $k=3$.
- **Precisión sobre §4 de E1.** Con cintas y lanzador apagado, la indistinguibilidad está justificada para pulsos y lecturas en la base computacional.
   - No se hereda para protocolos coherentes. La puerta de respuesta lee conjuntamente las cintas de $A_+$ y $B_-$, de modo que la extensión natural de $W$ no conmuta con ella.
   - No afirmo que haya fuga de información, sólo que falta esa prueba.

### No isomorfía y crecimiento: correctos
- **$N=37$.** Son correctos los triángulos (3 y 0), las bolas de radio 2 (9 y 13) y los destinos a tres pasos (13 y 16). Los grafos son transitivos en vértices, así que contar triángulos en el origen basta. La relación no nula mínima para $k=6$ tiene norma 7.
- **Familia $N=L^2+1$.** Con $L$ par ambos saltos son admisibles. Una diferencia de norma a lo sumo $L$ tiene suma acotada por $L^2<N$, luego debe ser cero. Eso exige norma al menos $L+1$.

### E1b: correcta
- **Tiempos.** $A_+$ se refleja en el paso 1, vuelve a la celda 1 en $N+1$ y cruza el origen como $A_+$ en $2N$. $B_+$ alcanza la celda 1 en $r$ y vuelve como $B_-$ en $2r$. No hay llegadas anteriores en esas pistas, y $2r<2N\le T$.
- **Reflector y cintas.** El bit ocupa el índice $t$ en el paso $t$, activo de 1 a $T$. Cada cinta guarda $T$ muestras sin sobrescribir.
- **Homogeneidad y reversibilidad.** Se cumplen. La asimetría está sólo en el estado inicial.
- **Duración.** La respuesta permanece en el origen hasta el paso $2T+1$, cuando el reloj repite el XOR.
- **Cuantificadores.** Para cada $B$ existe una extensión válida para todo $(N,k)$ con $N\le B$. No hay una regla única para todo $N$.

### Cota general de E2: correcta
- La cadena $\rho_i\le 2^mI/D_i\Rightarrow\rho_i^{\rm loc}\le 2^mI/d\Rightarrow p\le 2^m/H$ es válida para cualquier medición final. Para $H=360$ y $\delta=0{,}001$ da 9.
- Toda ancilla pura del lector debe contarse en $m$.
- La cota se refiere a pares etiquetados. Si sólo se pide el grafo, $H$ debe ser el número de clases de isomorfía.

### Construcción E2: correcta
- **Entradas traciales.** Las etiquetas son estacionarias, los paquetes no interactúan entre sí y el preparado no se desborda ni con todas las celdas marcadas.
- **Error exacto.** Como $B\ge N$, toda marca adicional se visita en la primera pasada, así que $q>\lfloor B/N\rfloor$. El acierto equivale a marca única, y la fórmula del error es exacta.
- **Colisión menor que la publicada.** Con $B=10$, la red $(8,5)$ con marcas en 0 y 7 da $(2,15,2,11)$ y responde $(5,3)$. No es una configuración periódica.
   - Para $B\le 9$ no hay respuestas falsas. Dos marcas dan $q\ge2$ y todo candidato exige $q=1$, de modo que todos los fallos son rechazos.
- **Precisión sobre el máximo.** $1-(1-2^{-b})^{B-1}$ se alcanza salvo en $B=6$, porque $N=6$ no tiene saltos admisibles. Ahí es sólo una cota.
- **Precisión sobre el reloj.** No controla ninguna puerta. Si el instante $T$ lo fija el contrato, sus 8 bits son prescindibles. Si el lector debe descubrir $T$ vigilando el reloj, eso ya es una lectura intermedia, prohibida por el contrato.
- **Precisión sobre la persistencia.** La respuesta viaja con el paquete y abandona el origen en el paso $T+1$.
- **Recursos.** Son correctos 150, 43, 67 y 6474, y también $O(\log B)$ bits preparados y $O(B\log B)$ por celda a error fijo.
- **Cuantificadores.** Para cada $B$ y $\delta$ existen $b$ y una regla válida para toda la familia.

### Obstáculo clásico: correcto en su dominio
- Ambas distribuciones de historias comparten una componente de masa $L^{1-N}$, de donde sale el error mínimo $L^{1-N}/2$.
- Requiere mismo $N$, preparación diagonal común, fondo uniforme, lectura pasiva y acción común sobre configuraciones constantes.
- No cubre intervenciones ni preparaciones coherentes, y no contradice E1b, cuyo fondo no es tracial.
- Es muy débil aquí, pues $L=2^{6474}$ para $B=37$, $b=16$. No acredita que el error de E2 sea óptimo.

## 3. Dictamen por programa

### `E1_verificar.py`: concuerda con la prueba
- El paso directo ejecuta transporte, espejo, registro y respuesta. El inverso los deshace en el orden correcto, incluido el bit móvil del lanzador.
- Los recuentos 360 y 2888 coinciden con $\sum(\varphi(N)-2)$ y $\sum\binom{\varphi(N)-2}{2}$. También coinciden las bolas, los triángulos, los destinos y los tiempos.
- **Precisiones:**
   - Las llegadas impresas (74, 38, 62) salen de un literal y una fórmula. La comprobación real está en los `assert` de `ensayo`.
   - `descifrar` no exige admisibilidad completa: $(p,q)=(4,2)$ devuelve un código no nulo para $(2,1)$. No afecta a E1b.
   - No se comprueban la familia general en $L$ ni los instrumentos cuánticos.

### `E2_verificar.py`: concuerda con la prueba
- Transporte, consulta en destino, avance de fase, XOR final e inversión son correctos. `trayectoria` y `directo` son cálculos distintos.
- El total 2592 es $32+256+256+1024+1024$. Hay 14 aciertos, luego 2578 fallos.
- Las 4 respuestas falsas se obtienen a mano, todas con marcas en 0 y $x$:

| Ley | $x$ | Respuesta |
|---|---:|---|
| $(8,5)$ | 7 | $(5,3)$ |
| $(9,4)$ | 6 | $(5,3)$ |
| $(10,3)$ | 5 | $(5,3)$ |
| $(10,7)$ | 5 | $(5,2)$ |

- El valor 0,0005491697 es correcto.
- **Precisiones:**
   - El reloj es una variable externa y su aserción es casi tautológica.
   - En las simulaciones completas de 37 celdas se fuerzan etiquetas exteriores no nulas. No se muestrea el error, que descansa en la prueba.

Las salidas son compatibles con los códigos. Eso no certifica que se generaran ejecutándolos.

## 4. Clasificación y reparación mínima

- **Fallos matemáticos:** ninguno encontrado.
- **Lagunas:** ninguna que afecte a las proposiciones. Quedan dos si se quiere afirmar más: la versión coherente de la comparación con lanzador apagado, y la identificación del portador de E2 con el transporte de E1.
- **Límite interpretativo:** se reconstruye un parámetro dentro de una familia conocida. No se infieren la localidad, las celdas, los puertos ni la homogeneidad.

Bastan cambios de redacción:

1. **E2, §1:** «La regla auxiliar usa por hipótesis las mismas aristas $\pm1,\pm k$ que el transporte de E1. Se identifica el par etiquetado de esa regla, no un grafo arbitrario.» Para que sea literalmente una extensión, añadir $U_k$ como factor y 4 cúbits por celda al recuento.
2. **E1, §4:** limitar la comparación con lanzador apagado a preparaciones y lecturas en la base computacional.
3. **E2, §2:** indicar que la respuesta sólo está garantizada en el origen en el instante $T$, que ese instante lo fija el contrato, y la excepción $B=6$.

Opcionalmente, para que la respuesta persista en E2, puede copiarse a un registro estacionario cuando el reloj marque $T$. Cuesta 11 bits preparados más con $B=37$ y da función real al reloj.

## 5. Cierre

**Queda justificado:**
- La indistinguibilidad exacta de E1a para todo protocolo finito en el origen, con los fondos indicados.
- La no isomorfía y la separación de crecimientos.
- La reconstrucción exacta de $(N,k)$ en E1b con la red en blanco.
- La cota $p\le 2^m/H$.
- La reconstrucción de E2 con preparación local y el error exacto enunciado.
- El obstáculo clásico en su dominio.

**No queda justificado:** reconstruir una geometría sin familia previa, atribuir la lectura de E2 a un transporte que no comparta su cableado por hipótesis, ni disponer de una regla única para todos los tamaños.

**Obligación pendiente:** ninguna demostración para las proposiciones tal como están enunciadas. Quedan las tres precisiones de redacción y, si se quiere certificar la reproducibilidad, ejecutar ambos programas. Extender al caso coherente la comparación con lanzador apagado sólo es obligatorio si se pretende afirmarla. **La ronda queda cerrada.**
