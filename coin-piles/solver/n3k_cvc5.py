"""Second solver for section 5 of PROOF.md.  Usage: python n3k_cvc5.py DIR   (DIR is the folder written by n3k.py)
Uses cvc5 only.  A check with a quantifier assumes "no reply works" and asks for a contradiction.  For the checks listed in
n3k_replies.json that assumption is replaced by finitely many of its instances, the replies in the list, and cvc5 shows that the
quantifier-free result is contradictory already.  The new assumption is weaker, so 'unsat' still proves the check, however the
replies were found.  The remaining checks are solved as they are."""
import glob,json,os,sys,time
import cvc5
HERE=os.path.dirname(os.path.abspath(__file__));REPLIES=json.load(open(os.path.join(HERE,'n3k_replies.json')));LANG=cvc5.InputLanguage.SMT_LIB_2_6
def solver(tm,logic):
    s=cvc5.Solver(tm);s.setOption('tlimit-per','300000');s.setLogic(logic);return s
def run(fn):
    replies=REPLIES.get(os.path.basename(fn)[1:4]);text=open(fn).read().split('(check-sat)')[0]
    tm=cvc5.TermManager();s=solver(tm,'LIA' if '(forall' in text or '(exists' in text else 'QF_LIA')
    p=cvc5.InputParser(s);p.setStringInput(LANG,text,fn);names=p.getSymbolManager()
    while True:
        c=p.nextCommand()
        if c.isNull(): break
        assert not c.invoke(s,names).strip()
    if replies is not None:
        *facts,claim=s.getAssertions();assert claim.getKind()==cvc5.Kind.FORALL and claim[0].getNumChildren()==8
        s=solver(tm,'QF_LIA')
        for f in facts: s.assertFormula(f)
        for r in replies:
            p.setStringInput(LANG,' '.join(r),fn);s.assertFormula(claim[1].substitute(list(claim[0]),[p.nextTerm() for _ in range(8)]))
    return str(s.checkSat()),replies
if __name__=='__main__':
    files=sorted(glob.glob(os.path.join(sys.argv[1],'q*.smt2')));t0=time.time();bad=[];certs=subs=0
    for fn in files:
        t=time.time();r,n=run(fn);certs+=n is not None;subs+=len(n or [])
        if r!='unsat': bad.append(os.path.basename(fn))
        if r!='unsat' or time.time()-t>20: print(os.path.basename(fn),r,f'{time.time()-t:.0f}s',flush=True)
    print(f'{len(files)} checks with cvc5, {len(bad)} open, {certs} of them by {subs} explicit replies in all, {time.time()-t0:.0f}s',*bad)
    sys.exit(bool(bad) or len(files)!=304)
