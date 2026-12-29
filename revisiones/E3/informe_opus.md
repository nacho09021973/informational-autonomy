<!-- Procedencia (escrita por ~/herramientas/revision/revision_ciega.sh @ 4a4fccaecc259da07956a30c50ea620f7e21ebd9; lo que sigue a la cabecera es la respuesta sin editar)
script sha256 0bd5b169c5a1662e022af9b3d1a8d816f1dae50a2c2b6a347aa3b19c89bb14e0; biblioteca sha256 af8f09a6b0e93f91a9b34ccbeba6ef48360e8cd5c6971616365fbd9c0528d51c
estado: COMPLETED; salida: 0; motivo de fin: cli_exit_0 (estado operativo, no validación del contenido)
modelo: claude-opus-5-6, esfuerzo: high, vía: claude -p sellado (2.1.358 (Claude Code))
opus.json sha256 ae5d135de05404d4fcf785c4aadf3657580482ee00f88ffa4517bf9b8802a29d
inicio: 2026-12-29T12:30:36Z  fin: 2026-12-29T12:32:35Z
documento: /home/ignac/informational-autonomy/revisiones/E3/README.md ; último commit observado: sin versionar ; sha256 de la copia enviada 37d17e2377f70b5c10e0b220bba7becd42ce7cd74607e615748485f157e943bc
documento: /home/ignac/informational-autonomy/revisiones/E3/ensayo.cpp ; último commit observado: sin versionar ; sha256 de la copia enviada 932098f7fb66f4ee3cf27a63f29854417b52426c0a7ec5304b7c69d3f7c55493
documento: /home/ignac/informational-autonomy/revisiones/E3/ensayos.csv ; último commit observado: sin versionar ; sha256 de la copia enviada d39ae809cab5e6f38f5302c6c9b52107cf2e59302766d323f5d79e90cf10a9c0
documento: /home/ignac/informational-autonomy/revisiones/E3/resumen.py ; último commit observado: sin versionar ; sha256 de la copia enviada 82a5e8f2126553240394d395b2d256aa157aef23cf28829273c30e1a4513917b
documento: /home/ignac/informational-autonomy/revisiones/E3/resultados.txt ; último commit observado: sin versionar ; sha256 de la copia enviada 31c1a86a7328c17cd3871d2a7c5425f0d2f70acb1abded7e765016080747df09
entrada_opus.txt sha256 c3d8167995fd156adf47d1e572f73daa694a26e0ff948d7f606d333c2ad1169b
respuesta sha256 1f4e4ab4ee21e00ae1c515f2d0efedb0c159fb04432c67308311b8dc7f4f4d96
-->

# Dictamen de E3 (e5fd5e0)

**Global: aceptable con correcciones menores.** No encuentro errores invalidantes. La matemática es correcta salvo una hipótesis omitida. Lo empírico está casi todo implicado por los teoremas, y el CSV muestra algo que el README calla: no hay señal de aprendizaje gradual.

No he compilado ni ejecutado nada. He leído el código y calculado a mano.

## Comprobaciones

**Indistinguibilidad: correcta.**
- 3 ≡ −1 (mod 4) y el sensor depende solo de x mod 4, así que la inducción y el acoplamiento valen.
- Los vecinos x±1, x±3 son todos los de paridad opuesta: K₄,₄, grado 4.
- AB lleva 0→1→0 y 0→1→4, con igual lectura. La marca persistente rompe el ejemplo.

**Cociente: correcto, con una hipótesis omitida.** «Si el número de estados disponibles coincide con el de clases, es biyectiva» exige clases *alcanzables*. Contraejemplo a la lectura literal:
- Los lugares 0 y 1 se intercambian con ambas acciones y leen 0 y 1. El lugar 2 es fijo, inalcanzable y lee 1. Hay tres clases, dos alcanzables.
- Un predictor con q0 y q2 (salida 0) y q1 (salida 1), donde q0,q2→q1, q1→q0 con A y q1→q2 con B, es exacto y usa tres estados. La aplicación no es inyectiva.

No afecta a C4 ni K4, donde A recorre los cuatro lugares.

**Convergencia: correcta.**
- Un camino mínimo entre 16 pares tiene como mucho 15 transiciones. Con el paso del desacuerdo son 16, y 21 rondas dan 336.
- La máscara favorable depende de la acción, pero el sorteo es independiente de ella, así que se conserva el factor 1/24.
- La exactitud es absorbente y la cota *c* es válida.

**Realización reversible: correcta como esquema, no programada.** El orden inverso restaura posición, mutación, intercambio, δ y error, y limpia los tres bits. Usa la tabla previa a la mutación, como `paso`. «Tres bits limpios por paso» no es el coste total: también se conservan la acción (1 bit) y el sorteo de 24 valores (5 bits en codificación fija).

**Código y datos: coherentes en lo comprobable.**
- El orden comparar, actualizar y mutar coincide con el README. `paso` no recibe ni posición ni red.
- `cola[32]` y la máscara de 32 bits bastan para C8×4.
- Las seis tablas exactas con q=x=0 son las 24 permutaciones que fijan p(0)=0.
- He contado 11 fallos en C4 y 10 en K4, lo que da 53, 54, 848 y 864.
- He decodificado las tablas 579365 (C4) y 124714 (K4): son isomorfas a su mundo y sus filas están bien alineadas.
- En C4, x final es siempre par, como exige un número par de pasos.

## Qué aporta cada resultado

**1. No hay señal de mejora gradual (interpretación, la objeción principal).** `choques/ultimo_choque` vale cerca de 0,505 en C4 y 0,51 en K4, tanto en ensayos cortos como largos:

| Ensayo | Choques / último choque | Tasa |
|---|---|---:|
| C4 41276 | 5556/11028 | 0,504 |
| C4 41273 | 997820/1976739 | 0,505 |
| K4 41313 | 8119/15924 | 0,510 |

Un predictor constante erraría 1/2 a largo plazo. Hasta el último choque, el agente no lo mejora en promedio. Estos agregados no excluyen mejoras transitorias, pero el patrón es de búsqueda aleatoria con parada, no de aproximación progresiva. «Un predictor que cambia al equivocarse» es exacto. «Se aprende el contenido de la tabla» necesita este matiz.

**2. La mutación local no muestra ventaja sobre sortear de nuevo.** Si en cada error se sortearan tabla y q uniformes, la probabilidad de acertar sería 24/2²², es decir, unos 175 000 errores esperados. Tratando los fallos como censurados y suponiendo tasa constante, estimo unos 510 000 errores por éxito en C4 y 520 000 en K4 (error relativo cercano al 14 %). Es alrededor del triple. El README evita afirmar eficiencia, pero sus propios datos permiten esta comparación.

**3. El control es válido, pero su resultado está casi determinado.** El argumento de uniformidad es correcto. Implica como mucho 128·24/2²⁰ ≈ 0,003 controles exactos esperados en total. El 0/64 comprueba la implementación y descarta que baste recibir la misma secuencia de cambios. No distingue aprendizaje de búsqueda ciega con parada. Para eso haría falta el control del punto 2.

**4. Las lesiones son un corolario.** En toda tabla exacta, cada acción es una permutación de cuatro estados. Alterar un solo destino rompe la inyectividad, luego la exactitud. 848/848 y 864/864 no podían salir de otro modo: prueban el auditor, no la robustez de lo aprendido.

**5. Programado frente a emergente.**
- *Programado:* cuatro estados (la capacidad mínima exacta), sensor, acciones, comparador, mutación y parada implícita al cesar los errores.
- *Obtenido por búsqueda:* una de las 24 codificaciones del autómata y su alineación.
- *Añadido por el investigador:* el grafo C4 o K4, al olvidar acciones y orientación. Es una red de transiciones etiquetada, no una métrica.

Con capacidad mínima, «exacto implica isomorfo» es minimización clásica de autómatas.

**¿Más que una obviedad?** Modestamente. El par de ocho lugares es un contraejemplo limpio y útil. El experimento ilustra los teoremas. Su dato no deducido aquí es el tiempo de búsqueda, de unos 10⁶ pasos, y el README no lo comenta.

## Limitaciones menores

- **Semillas compartidas:** C4 y K4 usan las mismas tablas iniciales, acciones y sorteos. Son ensayos pareados, no 128 independientes.
- **Control no auditable:** el CSV no guarda su tabla ni su estado. `resumen.py` solo suma esa columna.
- **Lesiones no recalculadas:** `resumen.py` comprueba `16*exacto`, sin repetir las alteraciones.
- **Comentario inexacto:** «Verificar el cociente y la conectividad» en `resumen.py`. Solo se verifican proyección y grado. La conectividad es trivial por A=+1.
- **Mundo de salto 3 sin simular:** `ensayo.cpp` solo incluye `doble` con B=−1. La proyección cubre el otro por teorema.

## Dictamen por afirmación

| Afirmación | Dictamen |
|---|---|
| Indistinguibilidad y cota 1/2 | Correcta |
| Cociente bien definido | Correcta |
| Biyección con capacidad mínima | Correcta añadiendo «alcanzables» |
| Convergencia casi segura | Correcta en el modelo ideal |
| 53/64 y 54/64 | Coherentes con el CSV; ejecución no verificada |
| Control 0/64 | Coherente; no recomprobable desde el CSV |
| Lesiones 100 % | Correcta, pero corolario |
| Realización reversible | Correcta como esquema; no implementada |
| «Se aprende» | Admisible solo como búsqueda con parada |
| Geometría física única | Bien excluida por el README |

## Correcciones mínimas

1. Escribir «coincide con el de clases **alcanzables**».
2. Añadir tras la tabla: «Hasta el último error la tasa de fallo ronda 0,505–0,51, sin mejora media sobre una constante. El proceso es una búsqueda aleatoria que se detiene al acertar».
3. Indicar que el resultado de las lesiones se sigue de la inyectividad y que el control tiene una esperanza inferior a 0,003.
4. Declarar que las semillas son pareadas entre mundos.
5. Precisar que los tres bits se suman a la cinta conservada de acciones y sorteos.
6. Corregir el comentario sobre conectividad.

Recomendable, no exigible: guardar tabla y q del control, y añadir el control de sorteo completo.

## No verificado

- Compilación, ejecución, ausencia de avisos, los `diff` y las aserciones, incluido el barrido de 2²⁰ tablas.
- La correspondencia de los archivos con el commit indicado.
- Las referencias a E2 y su «entorno tracial».
- El contenido y las páginas de las dos citas. Los temas me resultan plausibles de memoria, pero no las he consultado.
