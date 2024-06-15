
def stringlevel(x, depth):
	if type(x) is str:
		return [x]
	elif type(x) is int:
		return []
	elif depth == 0:
		return x
	else:
		retlist = []
		for y in x:
			retlist = retlist + stringflatten(y, depth - 1)
		return retlist


print(stringlevel(eval(input("Enter parse: ")), 3))
