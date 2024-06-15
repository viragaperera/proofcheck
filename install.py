import os,sys,subprocess

if os.name == 'nt':
    import ctypes

if os.name == 'nt':
    if ctypes.windll.shell32.IsUserAnAdmin() != 1:
        print("You must be the Adminstrator to run this!")
    else:
        subprocess.call([sys.executable, "setup.py", "install"])

if os.name == 'posix':
    if geteuid() > 0:
        print("You must be superuser to run this!")
    else:
        subprocess.call([sys.executable, "setup.py", "install"])
