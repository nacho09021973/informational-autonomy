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
| [Q7 · Distinguir dos leyes a lo largo del tiempo](manuscrito/Q7.pdf) | Ventana creciente: cota si las leyes conmutan, ninguna si no. Ventana fija: el error vuelve con huecos acotados. [LaTeX](manuscrito/Q7.tex) · [Controles](comprobar_q7.py). |
| [E1 · Reconstrucción de la estructura](investigaciones/estructura/README.md) | Redes indistinguibles desde una celda y reconstrucción autónoma con un reflector. Modelo finito separado de Q6. |
| [E2 · Preparación local](investigaciones/estructura/E2/README.md) | Reconstrucción probabilística en redes finitas con entorno tracial, coste local y colisiones. |
| [E3 · Predicción y geometría](investigaciones/estructura/E3/README.md) | Búsqueda por mutación y redes de igual tamaño indistinguibles bajo toda política. |
| [E4 · Sincronización sin recompensa](investigaciones/estructura/E4/README.md) | Una regla común para dos mundos y el límite de leer solo la memoria. |
| [E5 · Memoria para distinguir dos mundos](lean/E5.lean) | Prueba en Lean con los dos mundos de E4. Un controlador determinista y estacionario necesita un bit auxiliar para distinguirlos mientras los explora. [Sin exigir que los distinga](lean/E5SinApart.lean), basta cero memoria auxiliar. |
| [E6 · Estados totales para identificar mundo y posición](lean/E6.lean) | Prueba en Lean de una cota de estados internos para una familia de mundos. En los dos mundos de E4 el mínimo es cinco. La política y el lector están fijados por diseño. |
| [E6Cert · Certificar la identificación](lean/E6Cert.lean) | Prueba en Lean de cuándo una señal interna puede garantizar la identificación. Sin restricción de memoria inicial, ninguna señal estacionaria segura y viva existe. Para la tabla de E6 solo sirven los arranques 1 y 2, y la única señal segura y viva es «memoria = 4». [Auditoría y experimentos posteriores](revisiones/E6Cert/README.md). |
| [Imposibilidad del certificado de preparación](lean/GeneralImpossibility.lean) | Para la señal auxiliar de dos estados de la auditoría, ningún monitor determinista con inicio arbitrario puede certificar siempre su preparación sin falsos positivos. |
| [Certificación en universos reversibles](lean/CertReversible.lean) | Coste de preparar el estado inicial, plazo de aviso, tamaño del detector y cono causal. [Controles finitos](revisiones/E6Cert/scripts/cert_reversible.py). |
| [E8 · Información distribuida en universos infinitos](E8.md) | Con lectura fija \(R(t)=A_0(t)\oplus B_0(t)\) y desplazamientos opuestos, la identificación permanente exige que la preparación sea singular respecto del equilibrio. La densidad mínima es un bit por celda, y la construcción por correlaciones alcanza esa cota. |
| [E9 · Un bit de memoria](E9.md) | Con arranque preparado, un bit con actualización libre permite medio bit de preparación por celda. La nota distingue plazo fijo y acierto eventual y reproduce las dos convenciones de lectura inicial. |
| [E10 · Tres estados y el umbral de densidad cero](E10.md) | Con la lectura común en el instante inicial y sin reloj externo, hacen falta cuatro estados preparados con actualización libre para alcanzar densidad cero. La nota incluye los óptimos de dos y tres estados y una fórmula para memoria preparada reversible de cualquier tamaño. [Lean](lean/E10.lean) comprueba que esa fórmula es el mínimo exacto, con plazo fijo o aleatorio, y su ley para memorias grandes. También comprueba el umbral de cuatro estados. El resto de la nota no está formalizado. |
| [Estado y auditoría](AUDITORIA.md) | Qué se ha comprobado, errores corregidos, contratos pendientes y antecedentes |
| [Código](verificar.py) · [Salida](resultados.txt) | Reconstrucción ejecutable de los controles finitos |

La investigación nació de una pregunta sobre la persistencia de actividades colectivas en agentes artificiales. Los niveles I–VI estudian modelos clásicos. Q1–Q6 exploran modelos cuánticos por separado. No se han utilizado trazas internas de EIM-1 ni se infieren conciencia, intención o selección biológica. Cada cambio de regla introduce un modelo distinto. Las conclusiones no se acumulan automáticamente.

## ¿Cuándo puede un detector certificar la ley que observa?

En [CertReversible.lean](lean/CertReversible.lean) dos leyes reversibles actúan sobre los mismos $N$ microestados de un universo clásico finito. Ambas admiten los mismos $M>0$ inicios. El detector lee el estado presente sin reloj externo. Empieza con la señal apagada y debe emitir al menos un aviso. Cada aviso garantiza $H$ identificaciones correctas consecutivas, incluida la actual.

**Preparación y espera.** Si el primer aviso debe llegar en el paso 1, se cumple $M(H+2) \le N$. Si puede llegar hasta el paso $D$, se cumplen $N \ge M+2$ y $2M \le D(N-M)$. La construcción `Wait.Ring.attained` alcanza estas dos últimas cotas con $N=M+2$ y $D=M$ cuando $2H \le M+2$. Con inicios uniformes, el déficit de entropía respecto de la uniforme global es $\log_2(N/M)$ bits. Puede acercarse a cero a costa de esperar más.

**Alcance del detector.** En un anillo completo con $q$ símbolos por celda, si la señal y la estimación solo ven $r$ celdas fijas, se cumple $M/N \le 1-2/q^r$. Cada ley necesita su propio patrón de aviso y ninguno puede estar presente al arrancar. En el ejemplo de dos pistas, las reglas de evolución tienen radio uno para todos los tamaños. El aviso examina $H$ celdas. Ese alcance creciente permite que el déficit tienda a cero mientras $H$ crece.

**Cono causal y memoria.** Si cada patrón posible del pasado causal del detector admite un inicio en cada ley, ambas pueden producir la misma vista final. En ese instante, una señal sin falsos positivos debe permanecer apagada. En un sistema finito reversible, si todos los patrones de la vista local son posibles al arrancar, la recurrencia mantiene la obstrucción incluso tras descartar un transitorio. Un auditor que guarda la primera muestra dispone de una referencia adicional. En los inicios `Ready` del anillo identifica la pista móvil en un máximo de $H-1$ pasos.

Lean comprueba las cotas de cardinalidad, las construcciones y los resultados de indistinguibilidad bajo sus hipótesis. El recuento probabilístico de bloques y el error óptimo con historial se derivan en comentarios del archivo y se contrastan con controles finitos. El caso infinito con correlaciones iniciales distribuidas se trata en [E8](E8.md): con la lectura fija de esa nota, la identificación permanente exige una preparación singular respecto del equilibrio, con densidad mínima de un bit por celda.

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

Los controles finitos de Q7 sólo necesitan NumPy y se ejecutan con `python comprobar_q7.py`.

La búsqueda exploratoria opcional en `explorar_q6.py` requiere SciPy. Para compilar el manuscrito con referencias resueltas se ejecuta dos veces `pdflatex -output-directory=manuscrito manuscrito/Q6.tex`.

### Controles de certificación reversible

Desde la raíz, con Python 3 y las aserciones habilitadas, basta la biblioteca estándar.

```bash
python3 revisiones/E6Cert/scripts/cert_reversible.py
```

El control de bloques recorre 1.450.240 configuraciones en siete casos y comprueba 77.480 avisos. En otro ensayo, para un anillo de ocho celdas, leyes equiprobables e inicio uniforme, el error óptimo de una instantánea permanece en 1/2. Al conservar las muestras de la celda desde el paso 0 hasta el 7, baja a 1/256.

### Pruebas en Lean

Desde la carpeta `lean/`, con la versión fijada en `lean-toolchain`:

```bash
lake exe cache get
lake build
```

`lake build` compila Q6 y E10 con Mathlib, los dos archivos de E5, E6 y el grupo `Certificacion` con `E6Cert.lean`, `GeneralImpossibility.lean` y `CertReversible.lean`. Para comprobar solo la última prueba sin Mathlib, la cabecera de [CertReversible.lean](lean/CertReversible.lean) incluye los comandos que usan E5 y la biblioteca estándar.

## Estado actual

Se han propuesto extensiones de V-E a V-G a la fuente simplificada y a la regla 184 con memoria. Los controles básicos de esta variante están en `verificar.py`. Queda pendiente la revisión independiente de las demostraciones. El [teorema candidato para emisiones de filas independientes](OBSERVADORES.md#teorema-candidato-para-emisiones-de-filas-independientes) separa las hipótesis de obstrucción y recuperación. Su alcance excluye las corrientes acopladas originales. No hay una reivindicación de prioridad científica.

El proyecto es independiente de [qca-causal-cones](https://github.com/nacho09021973/qca-causal-cones) y [limite](https://github.com/nacho09021973/limite). Comparte con ellos el interés por la localidad y el coste físico de observar. Q5 obtiene el óptimo de VI en la cadena infinita para dos leyes y lectura del registro preparado. En redes finitas el límite superior es 1/2. Véanse la [revisión de la versión inicial](revisiones/Q5/informe_opus.md) y los [antecedentes](ANTECEDENTES_Q5.md). No se establece una extensión relativista.

Material elaborado con asistencia de IA a partir de una investigación conversacional. Se conserva el razonamiento técnico, las hipótesis y los resultados de control. Se omiten los datos privados de la conversación.
