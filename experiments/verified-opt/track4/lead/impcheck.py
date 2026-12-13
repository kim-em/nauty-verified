import subprocess,re,os,sys
os.chdir(sys.argv[1])
files=set(subprocess.check_output(['git','ls-files','proof/Track4'],text=True).split())
bad=0
for f in sorted(files):
    if not f.endswith('.lean'): continue
    for line in open(f):
        m=re.match(r'import\s+(Track4\.\S+)',line)
        if m:
            p='proof/'+m.group(1).replace('.','/')+'.lean'
            if p not in files:
                print(f,'imports uncommitted',m.group(1)); bad+=1
print('bad',bad)
