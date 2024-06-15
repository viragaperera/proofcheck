import os

os.chdir("tex")

if "rules.tex" in os.popen("kpsewhich rules.tex").read():
	pass
#	os.remove("rules.tex")
else:
	print("rules.tex not installed in TeX directory")
	raise SystemExit
if "common.tex" in os.popen("kpsewhich common.tex").read():
	pass
#	os.remove("common.tex")
else:
	print("common.tex not installed in TeX directory")
	raise SystemExit
if os.name == 'nt':
        os.system("parse.py common")
        os.system("parse.py divides")
        os.system("parse.py divides")
        os.system("parse.py indnum")
        os.system("parse.py lukasiewicz")
        os.system("parse.py cantor")
        os.system("parse.py cantor")
        os.system("parse.py hilbert")
        os.system("parse.py hilbert")
        os.system("check.py divides .")
        os.system("check.py indnum .")
        os.system("check.py lukasiewicz .")
        os.system("check.py cantor .")
        os.system("check.py hilbert .")
else:
        os.system("parse common")
        os.system("parse divides")
        os.system("parse divides")
        os.system("parse indnum")
        os.system("parse lukasiewicz")
        os.system("parse cantor")
        os.system("parse cantor")
        os.system("parse hilbert")
        os.system("parse hilbert")
        os.system("check divides .")
        os.system("check indnum .")
        os.system("check lukasiewicz .")
        os.system("check cantor .")
        os.system("check hilbert .")
