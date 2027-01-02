# Auditoría de E7

Auditoría de `lean/E7.lean` en el commit `701f271` de la rama `codex/e7-incompletitud-reversible`, que no está en `main` (SHA-256 del fichero `2d460928dc34bce1f8ab0b3a0d9ed6cd840cf0cc610d337592c45e3ee6470ea4`). La hizo Claude (IA) por encargo humano, el 1 y 2 de enero de 2027. No ha pasado una revisión humana independiente.

## Veredicto

**Los teoremas son correctos tal como están enunciados.** El fichero compila con Lean 4.37.1, `--trust=0` y `-DwarningAsError=true`, sin `sorry`. Los 14 teoremas que lista usan como máximo `propext`, `Classical.choice` y `Quot.sound`.

La diagonal y sus dos corolarios son condicionales. El fichero no construye ningún caso que cumpla sus hipótesis.

## Qué se ha comprobado

- **Red.** `reversible` da la inversa a ambos lados para toda configuración. `local_both` acota las dos reglas a radio uno. `timing` es una equivalencia, así que también excluye falsas alarmas.
- **Recuentos de la cabecera.** Son correctos: 4(n+2) símbolos y 4·(4(n+2))² estados por celda.
- **Control.** `Control.direct` evalúa las celdas en el núcleo de Lean, sin pasar por la prueba de simulación.
- **Lógica.** Las hipótesis de `detector_G2` no son contradictorias. [`NoVacio.lean`](NoVacio.lean) construye un cálculo consistente y un `Bridge` con el programa `probe`. Es un modelo de juguete, con la caja siempre verdadera, y no dice nada sobre PA.
- **Frase de la cabecera** «La sola consistencia no excluye probar la negación». En E7 es solo un comentario. `prueba_la_negacion`, en `NoVacio.lean`, la demuestra para ese mismo modelo.

## Observaciones

1. **Falta un caso de la diagonal.** `independent`, `no_cpu_repeat` y `unbounded_visits` suponen `Searches` y `FiniteEvidence`; los dos últimos, además, certificados de bucle. Las hipótesis se pueden cumplir por un argumento estándar, no formalizado [UNVERIFIED]:
   - se toma una codificación inyectiva y efectiva de los programas;
   - con entrada `code P`, el juez simula `P` sobre `code P`;
   - responde `false` si ve la luz, y `true` si ve una parada con `false` en el origen o una configuración repetida;
   - `check` acepta `k` si el juez ya ha respondido en el paso `k`.

   Las respuestas no chocan, por `exclusive` y `cert_sound`. Falta escribir ese juez como `Tape.Program`, es decir, compilar una máquina universal.
2. **`check` no es un sistema de pruebas.** Es una función cualquiera. Lo demostrado en `Diagonal` es un argumento de parada. Llamarlo incompletitud exige además un verificador concreto, como ya avisa la cabecera.
3. **`trueAt` está poco restringido.** Es un predicado arbitrario con dos condiciones, `meaning` y `meaningNot`. La parte «la frase es verdadera» de `detector_G2` sale directamente de ellas.
4. **La reversibilidad es de la red, no de la máquina de cinta.** Cada paso se escribe en una fila nueva y se conserva la anterior. El espacio ocupado crece con el tiempo.
5. **`lake build` no comprueba E7.** En ese commit, `lakefile.toml` no lo incluye. Hay que compilarlo con la orden de su cabecera.

## Corrección

El informe entregado en la conversación decía que la diagonal «puede ser vacía». Era demasiado fuerte: el argumento de la observación 1 da un modelo, a falta de formalizarlo.

## Reproducción

Desde la raíz del repositorio, con Lean 4.37.1:

```bash
d=$(mktemp -d)
git fetch origin codex/e7-incompletitud-reversible
git show 701f271:lean/E7.lean > "$d/E7.lean"
cp revisiones/E7/NoVacio.lean "$d/"
cd "$d"
lean --trust=0 -DwarningAsError=true -o E7.olean E7.lean
LEAN_PATH=. lean --trust=0 -DwarningAsError=true NoVacio.lean
```
