import sys
name, what = sys.argv[1], sys.argv[2]
rows = [l.split()[-1] for l in sys.stdin]
rows = ['⟨0,0,0,0,0,0,0⟩' if r == 'FAIL' else r for r in rows]
print(f'import OrderSix.Check\n\n/-! Certificates: {what}. Written by `certificates/make.sh`. A line of zeros is a word that is not excluded. -/\n')
print('set_option maxRecDepth 100000\n\nnamespace OrderSix\n')
print(f'def c{name} : List Cert := [')
print(',\n'.join(rows) + ']\n\nend OrderSix')
