from exp2_data import *
H=40
# settling time per start
for s in range(5):
    worst=0
    for i in (0,1):
        for x in range(4):
            tr=traj(i,x,s,H)
            # last time incorrect, then +1 = first time from which correct forever
            lastbad=max([t for t in range(H) if not tr[t][1]], default=-1)
            worst=max(worst,lastbad+1)
            print(s, 'K' if i else 'C', x, 'obs', ''.join(f"{p[0]}{'T' if p[1] else 'F'}" for p,_ in tr[:14]), 'corr', ''.join('1' if c else '0' for _,c in tr[:14]), 'settles', lastbad+1)
    print('start', s, 'settling', worst)
