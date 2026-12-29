# Autonomía informacional

*Symmetry, Memory and Reliability in Locally Interacting Information Systems*

**Cuaderno de investigación abierto · 25 de diciembre de 2026 · resultados candidatos sin arbitraje humano.**

¿Qué coste imponen la localidad, la memoria finita y la simetría cuando un colectivo debe reconocer un bit distribuido con una probabilidad de error muy pequeña?

El caso de estudio distribuye un signo por plano de una red cúbica. Su producto es invisible para quien desconozca un plano completo. Estudiamos qué recursos necesita una dinámica local para conservarlo, leerlo y distinguir historias que terminarían confundiendo a un observador finito.

## Mapa de lectura

| Documento | Contenido |
|---|---|
| [Modelos y derivaciones](MODELOS.md) | Origen de la pregunta, coordinación, niveles I–IV-F, clasificación espectral y ruido |
| [Tiempo de recuperación](RECUPERACION.md) | V-B a V-D. Cono causal, partículas y estimador sin marcas |
| [Observadores y simetría](OBSERVADORES.md) | V-E a V-G. Historias adversas, memoria, contador distribuido y obstrucción estocástica |
| [Identificabilidad interna](IDENTIFICABILIDAD.md) | VI. Registro finito dentro de un universo reversible, error al distinguir su ley y cota candidata |
| [Registros e identificabilidad cuántica](CUANTICA.md) | Q1–Q5. Redundancia, acceso y efecto de la preparación en dos leyes unitarias locales |
| [Estado y auditoría](AUDITORIA.md) | Qué se ha comprobado, errores corregidos, contratos pendientes y antecedentes |
| [Código](verificar.py) · [Salida](resultados.txt) | Reconstrucción ejecutable de los controles finitos |

La investigación nació de una pregunta sobre la persistencia de actividades colectivas en agentes artificiales. Los niveles I–VI estudian modelos clásicos. Q1–Q5 exploran modelos cuánticos por separado. No se han utilizado trazas internas de EIM-1 ni se infieren conciencia, intención o selección biológica. Cada cambio de regla introduce un modelo distinto. Las conclusiones no se acumulan automáticamente.

## Reproducción

Probado con Python 3.12.16 y NumPy 2.3.5. Desde la raíz, en un entorno con NumPy instalado:

```bash
python verificar.py > nueva_salida.txt
diff -u resultados.txt nueva_salida.txt
```

El programa no requiere red, GPU ni datos externos. Las aserciones deben estar activas. Las pruebas anteriores usan la semilla 42 y Q5 usa la 591. Las ejecuciones reconstruyen los ensayos de las notas, sin atribuirles la condición de artefactos originales ni de revisión externa.

## Estado actual

Se han propuesto extensiones de V-E a V-G a la fuente simplificada y a la regla 184 con memoria. Los controles básicos de esta variante están en `verificar.py`. Queda pendiente la revisión independiente de las demostraciones. El [teorema candidato para emisiones de filas independientes](OBSERVADORES.md#teorema-candidato-para-emisiones-de-filas-independientes) separa las hipótesis de obstrucción y recuperación. Su alcance excluye las corrientes acopladas originales. No hay una reivindicación de prioridad científica.

El proyecto es independiente de [qca-causal-cones](https://github.com/nacho09021973/qca-causal-cones) y [limite](https://github.com/nacho09021973/limite). Comparte con ellos el interés por la localidad y el coste físico de observar. Q5 obtiene el óptimo de VI en la cadena infinita para dos leyes y lectura del registro preparado. En redes finitas el límite superior es 1/2. Véanse la [revisión de la versión inicial](revisiones/Q5/informe_opus.md) y los [antecedentes](ANTECEDENTES_Q5.md). No se establece una extensión relativista.

Material elaborado con asistencia de IA a partir de una investigación conversacional. Se conserva el razonamiento técnico, las hipótesis y los resultados de control. Se omiten los datos privados de la conversación.
