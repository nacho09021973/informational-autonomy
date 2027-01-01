# Auditoría de E6Cert y experimentos posteriores

Auditoría adversarial de [`lean/E6Cert.lean`](../../lean/E6Cert.lean) en el commit `48f0053810610967ab515bae4bdedb107021c0d6`, con [`lean/E5.lean`](../../lean/E5.lean) y [`lean/E6.lean`](../../lean/E6.lean). La rama `codex/e7-incompletitud-reversible` se consultó en `701f271`, archivo `lean/E7.lean`.

Resultados candidatos, sin arbitraje humano.

## Veredicto

**PASS_WITH_REPAIRS.** Los teoremas de `E6Cert.lean` son correctos. `E5.lean`, `E6.lean` y `E6Cert.lean` compilan con Lean 4.37.1 y `-DwarningAsError=true`. `#print axioms` solo da `propext`, `Classical.choice` y `Quot.sound`. `E7.lean` de la rama indicada también compila, con los mismos axiomas.

No hay contraejemplo a lo formalizado. Hay tres correcciones de enunciado informal:

1. El pulso «memoria = 4» se apaga al paso siguiente y reaparece. En los arranques 1 y 2 vuelve cada 6 pasos en C4 y cada 4 en K4. No es un certificado de un solo uso.
2. La unicidad de esa señal exige viveza. Para los arranques 1 y 2 también son seguras, pero no vivas, «memoria = 4 ∧ sensor» y «memoria = 4 ∧ ¬sensor».
3. La imposibilidad general, cuando cualquier memoria inicial es admisible, es elemental. Todo par local `(memoria, sensor)` aparece en el instante 0 en ambos mundos, y la estimación del mundo es función de ese par. No intervienen la memoria finita, los ciclos ni la optimalidad de cinco estados.

## Afirmaciones auditadas

- `arbitrary_start`: si la señal es segura desde toda memoria inicial, es idénticamente falsa.
- `characterization`: para la tabla `five`, una señal es segura y viva si y solo si el arranque es 1 o 2 y la señal es el pulso «memoria = 4».
- `unique`: la única señal segura y viva es ese pulso.
- `first`: el primer certificado está en `t = 5 − x₀`.
- `one_step`: si la señal está encendida en `t`, está apagada en `t+1`. No afirma que no vuelva.

La enumeración independiente de las 1.024 funciones booleanas, con validez infinita comprobada por ciclos, da:

| Arranque | Señales seguras | Seguras y vivas |
|---|---|---|
| 0 | 8 | 0 |
| 1 | 4 | 1 |
| 2 | 4 | 1 |
| 3 | 2 | 0 |
| 4 | 1 | 0 |

El primer pulso en los arranques 1 y 2 cae en 5, 4, 3 y 2 para `x₀ = 0, 1, 2, 3`.

## Memoria propia de la señal

Si el estado inicial de la señal es fiable, bastan 2 estados extra para certificar de forma segura y viva desde cualquier memoria inicial del controlador. Con 1 estado extra no basta. Si la salida no puede usar la entrada actual, el mínimo es 3 estados.

Si el estado inicial de la señal también puede ser arbitrario, es imposible para cualquier número de estados, por la misma obstrucción del instante 0.

Una ventana preparada, que empieza con un símbolo de inicio, certifica desde longitud 3. Con búfer inicial arbitrario, no.

Un registro congelado con la memoria inicial no basta, aunque la copia sea fiel. Para los valores 0, 3 y 4 del registro no hay señal segura y viva.

La preparación no desaparece: se traslada al estado inicial de la señal.

## Certificar la propia preparación

Un monitor preparado de 2 estados puede certificar que la señal de 2 estados empezó en `q = 0`, si el monitor empieza preparado y a la vez que la señal. Con 1 estado no basta.

[`lean/GeneralImpossibility.lean`](../../lean/GeneralImpossibility.lean) demuestra que ningún monitor determinista con estado inicial arbitrario puede hacerlo siempre y sin falsos positivos, sea cual sea su número de estados, incluso infinito. El argumento usa un solo caso en C4: desde la posición 2, la memoria 4 y `q = 1`, un paso lleva a la posición 3, la memoria 1 y `q = 0`. Si el monitor arranca la ejecución preparada en el estado que alcanzó en la no preparada, ambas emiten lo mismo desde ahí.

El teorema vale para esa señal concreta y para monitores que leen `(memoria, sensor, q)`. No contradice que un monitor preparado sí certifique. La regresión de certificados sobre la preparación solo se detiene si algún nivel tiene una preparación garantizada desde fuera.

Compila con `-DwarningAsError=true`, sin `sorry`, y depende solo de los axiomas estándar.

## Límites

La garantía de E6Cert es externa. No hay conexión legítima con Gödel, Tarski o Löb: el sistema es finito y decidible, y la obstrucción es de indistinguibilidad en el instante inicial. Un puente con E7 exigiría codificar la señal como fórmula, un sistema de pruebas interno, condiciones de derivabilidad y un lema diagonal. Nada de eso está en E6Cert.

## Scripts

Los programas de [`scripts/`](scripts/) reproducen la enumeración, las ventanas, el registro congelado y la comparación de trazas. Dependen unos de otros dentro de esa carpeta. No forman parte de `lake build`.
