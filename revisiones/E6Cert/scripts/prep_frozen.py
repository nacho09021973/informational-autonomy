# Frozen register r copies q0 at t=0 and never changes.
# Certificate: emit iff r==0. Check soundness/liveness for preparation.
for r_mode in ['reliable','arbitrary']:
  bad=[]
  for q0 in (0,1):
    rs = [q0] if r_mode=='reliable' else [0,1]
    for r in rs:
      emit = (r==0)
      prepared = (q0==0)
      if emit and not prepared:
        bad.append((q0,r,'unsound'))
      if prepared and not emit:
        bad.append((q0,r,'not live'))
  print(r_mode, 'fallos', bad)
