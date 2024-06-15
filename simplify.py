
def simplify(x):
	y =  flatten(stratasimp(stratify(x)))
	return y
	
def stratasimp(x):
	if type(x) is not list:
		return x
	y = [stratasimp(t) for t in x]
	new_y = stratumsimp(y)
	while new_y != y:
		y = new_y
		new_y = stratumsimp(y)
	return y
	if type(y) is not list:
		return [y]
	else:
		return y

def binexpr(termset,operator):
	retlist = ['(']
	for x in termset:
		retlist = retlist + [x, operator]
	retlist.pop()
	retlist = retlist + [')']
	return retlist

def noduples(x):
	new_x = []
	for y in x:
		if y in new_x:
			pass
		else:
			new_x.append(y)
	return new_x

def stratumsimp(x):
	if type(x) is not list:
		return x
	if len(x) == 1:
		return x
	if len(x) == 3 and x[0] == '(' and x[-1] == ')':
		return x[1]
	if all([(t == '&') for t in x[2:-2:2]]) and 'set()' in x:
		return 'set()'
	if all([(t == '&') for t in x[2:-2:2]]) and \
		len(noduples(x[1:-1:2])) < len(x[1:-1:2]):
		return binexpr(noduples(x[1:-1:2]), '&')
	if all([(t == '|') for t in x[2:-2:2]]) and 'set()' in x:
		y = x[1:-1:2]
		y.remove('set()')
		return binexpr(y, '|')
	if all([(t == '|') for t in x[2:-2:2]]) and \
		len(noduples(x[1:-1:2])) < len(x[1:-1:2]):
		return binexpr(noduples(x[1:-1:2]), '|')
	if all([(t == '-') for t in x[2:-2:2]]) and x[1] == 'set()':
		return 'set()'
	if all([(t == '-') for t in x[2:-2:2]]) and \
		 all([(t == 'set()') for t in x[3:-1:2]]):
		return x[1] 
	return x

def stratify(x, tree = [[]]):
	if x == []:
		return tree[0]
	tail = x[1:]
	first = x[0]
	if first == '(':
		newtree = tree + [['(']]
	elif first == ')':
		last = tree[-1] + [')']
		nextlast = tree[-2] + [last]
		newtree = tree[:-2] + [nextlast]
	else:
		last = tree[-1] + [first]
		newtree = tree[:-1] + [last]
	return stratify(tail, newtree)

def flatten(x):
	if type(x) is not list:
		return [x]
	flat = []
	for y in x:
		if type(y) is list:
			flat = flat + flatten(y)
		else:
			flat = flat + [y]
	return flat
		
if __name__ == '__main__':
	trace = eval(input("Enter tracer expression: "))
	print()
#	print("RESULT")
	print("RESULT")
	print(simplify(trace))
#	print(flatten(trace))
