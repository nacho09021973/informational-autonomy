from verify_cycle import check
delta=[[1, 1, 1, 0, 0, 1, 1, 0, 0, 1], [2, 1, 0, 1, 1, 1, 2, 1, 2, 1], [1, 0, 2, 1, 0, 2, 1, 1, 2, 2]]
out=[False, False, True]
print('moore3 fixed', check(delta,out,True,[0]))
print('moore3 all init', check(delta,out,True,[0,1,2]))
