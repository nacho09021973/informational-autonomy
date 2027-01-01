# Autonomía informacional

*Symmetry, Memory and Reliability in Locally Interacting Information Systems*

**Cuaderno de investigación abierto · 25 de diciembre de 2026 · resultados candidatos sin arbitraje humano.**

¿Qué coste imponen la localidad, la memoria finita y la simetría cuando un colectivo debe reconocer un bit distribuido con una probabilidad de error muy pequeña?

El caso de estudio distribuye un signo por plano de una red cúbica. Su producto es invisible para quien desconozca un plano completo. Estudiamos qué recursos necesita una dinámica local para conservarlo, leerlo y distinguir historias que terminarían confundiendo a un observador finito.

## Manuscrito Q6

[A Noncommutative Dubins–Pitman Inequality and the Limits of Internal Identification of Quantum Dynamics](manuscrito/Q6.pdf) · [LaTeX](manuscrito/Q6.tex) · [Investigación de prioridad](investigaciones/Q6/prioridad.md)

Borrador en inglés sin arbitraje humano ni reivindicación de prioridad. Las dos revisiones de Claude Opus 5.6 examinaron las pruebas en español. La versión inglesa y la reducción al operador de Scott no han recibido revisión externa.

## Mapa de lectura

| Documento | Contenido |
|---|---|
| [Modelos y derivaciones](MODELOS.md) | Origen de la pregunta, coordinación, niveles I–IV-F, clasificación espectral y ruido |
| [Tiempo de recuperación](RECUPERACION.md) | V-B a V-D. Cono causal, partículas y estimador sin marcas |
| [Observadores y simetría](OBSERVADORES.md) | V-E a V-G. Historias adversas, memoria, contador distribuido y obstrucción estocástica |
| [Identificabilidad interna](IDENTIFICABILIDAD.md) | VI. Registro finito dentro de un universo reversible, error al distinguir su ley y cota candidata |
| [Registros e identificabilidad cuántica](CUANTICA.md) | Q1–Q5. Redundancia, acceso y efecto de la preparación en dos leyes unitarias locales |
| [Q6 · Lectura ampliada](Q6.md) | Cota candidata para mediciones conjuntas en cualquier región finita fija que contiene el registro. [Antecedentes y segunda prueba](investigaciones/Q6/README.md). |
| [E1 · Reconstrucción de la estructura](investigaciones/estructura/README.md) | Redes indistinguibles desde una celda y reconstrucción autónoma con un reflector. Modelo finito separado de Q6. |
| [E2 · Preparación local](investigaciones/estructura/E2/README.md) | Reconstrucción probabilística en redes finitas con entorno tracial, coste local y colisiones. |
| [E3 · Predicción y geometría](investigaciones/estructura/E3/README.md) | Búsqueda por mutación y redes de igual tamaño indistinguibles bajo toda política. |
| [E4 · Sincronización sin recompensa](investigaciones/estructura/E4/README.md) | Una regla común para dos mundos y el límite de leer solo la memoria. |
| [E5 · Memoria para distinguir dos mundos](lean/E5.lean) | Prueba en Lean con los dos mundos de E4. Un controlador determinista y estacionario necesita un bit auxiliar para distinguirlos mientras los explora. [Sin exigir que los distinga](lean/E5SinApart.lean), basta cero memoria auxiliar. |
| [E6 · Estados totales para identificar mundo y posición](lean/E6.lean) | Prueba en Lean de una cota de estados internos para una familia de mundos. En los dos mundos de E4 el mínimo es cinco. La política y el lector están fijados por diseño. |
| [E6Cert · Certificar la identificación](lean/E6Cert.lean) | Prueba en Lean de cuándo una señal interna puede garantizar la identificación. Sin restricción de memoria inicial, ninguna señal estacionaria segura y viva existe. Para la tabla de E6 solo sirven los arranques 1 y 2, y la única señal segura y viva es «memoria = 4». [Auditoría y experimentos posteriores](revisiones/E6Cert/README.md). |
| [Imposibilidad del certificado de preparación](lean/GeneralImpossibility.lean) | Prueba en Lean de que ningún monitor determinista con estado inicial arbitrario certifica que esa señal empezó preparada, sea cual sea su número de estados. |
| [Estado y auditoría](AUDITORIA.md) | Qué se ha comprobado, errores corregidos, contratos pendientes y antecedentes |
| [Código](verificar.py) · [Salida](resultados.txt) | Reconstrucción ejecutable de los controles finitos |

La investigación nació de una pregunta sobre la persistencia de actividades colectivas en agentes artificiales. Los niveles I–VI estudian modelos clásicos. Q1–Q6 exploran modelos cuánticos por separado. No se han utilizado trazas internas de EIM-1 ni se infieren conciencia, intención o selección biológica. Cada cambio de regla introduce un modelo distinto. Las conclusiones no se acumulan automáticamente.

## Reproducción

Probado con Python 3.12.16 y NumPy 2.3.5. Desde la raíz, en un entorno con NumPy instalado:

```bash
python verificar.py > nueva_salida.txt
diff -u resultados.txt nueva_salida.txt
```

El programa no requiere red, GPU ni datos externos. Las aserciones deben estar activas. Las pruebas anteriores usan la semilla 42 y Q5 usa la 591 y Q6 la 692. Las ejecuciones reconstruyen los ensayos de las notas, sin atribuirles la condición de artefactos originales ni de revisión externa.

### Controles adicionales de Q6

Con NumPy y SymPy, desde la raíz y con las aserciones activas, se pueden reproducir los controles exactos y los dos lotes numéricos.

```bash
set -eo pipefail
python comprobar_q6.py
python investigaciones/Q6/verificar_covarianza.py | diff -u investigaciones/Q6/resultados.txt -
python investigaciones/Q6/verificar_marcos.py | diff -u investigaciones/Q6/resultados_marcos.txt -
```

La búsqueda exploratoria opcional en `explorar_q6.py` requiere SciPy. Para compilar el manuscrito con referencias resueltas se ejecuta dos veces `pdflatex -output-directory=manuscrito manuscrito/Q6.tex`.

### Pruebas en Lean

Desde la carpeta `lean/`, con la versión fijada en `lean-toolchain`:

```bash
lake exe cache get
lake build
```

Se compilan las cotas de Q6, que usan Mathlib, los dos archivos de E5 y E6, que solo usan Std. `lean E5.lean` comprueba E5 sin descargar Mathlib. La cabecera de `E6.lean` explica cómo comprobar E6 sin ella.

## Estado actual

Se han propuesto extensiones de V-E a V-G a la fuente simplificada y a la regla 184 con memoria. Los controles básicos de esta variante están en `verificar.py`. Queda pendiente la revisión independiente de las demostraciones. El [teorema candidato para emisiones de filas independientes](OBSERVADORES.md#teorema-candidato-para-emisiones-de-filas-independientes) separa las hipótesis de obstrucción y recuperación. Su alcance excluye las corrientes acopladas originales. No hay una reivindicación de prioridad científica.

El proyecto es independiente de [qca-causal-cones](https://github.com/nacho09021973/qca-causal-cones) y [limite](https://github.com/nacho09021973/limite). Comparte con ellos el interés por la localidad y el coste físico de observar. Q5 obtiene el óptimo de VI en la cadena infinita para dos leyes y lectura del registro preparado. En redes finitas el límite superior es 1/2. Véanse la [revisión de la versión inicial](revisiones/Q5/informe_opus.md) y los [antecedentes](ANTECEDENTES_Q5.md). No se establece una extensión relativista.

Material elaborado con asistencia de IA a partir de una investigación conversacional. Se conserva el razonamiento técnico, las hipótesis y los resultados de control. Se omiten los datos privados de la conversación.
