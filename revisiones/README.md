# Revisiones ciegas

Las carpetas Q5, Q6, Q6_covarianza, E1_E2 y E3 conservan los documentos enviados,
el encargo, el estado, el diagnóstico y el informe con su procedencia.
Herramientas `4a4fcca`. El registro bruto `opus.json` contiene metadatos de
sesión y se conserva en local. Su SHA-256 figura en cada informe.
El extracto público se obtiene en cada carpeta mediante

```bash
jq -c 'select(.type=="result") | {type,subtype,is_error,modelos:(.modelUsage|keys),result}' opus.json > resultado_publico.json
```
