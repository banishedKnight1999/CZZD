"""Rebuild the original three-panel Figure 5 from analytical thresholds and both new channel simulations."""
from pathlib import Path
from bounds import threshold_percent
import numpy as np
import matplotlib as mpl
mpl.use('Agg')
from matplotlib import pyplot as plt
from matplotlib.patches import Patch
import csv
HERE=Path(__file__).resolve().parent
ROOT=HERE
mpl.rcParams.update({'font.sans-serif':['Arial','Helvetica','DejaVu Sans'],'mathtext.fontset':'stix',
                     'axes.unicode_minus':False,'pdf.fonttype':42,'ps.fonttype':42,'font.size':8.4,
                     'axes.linewidth':.85,'legend.fancybox':True,'legend.edgecolor':'#CBD5E1'})
navy='#0F172A'
green='#1D7358'
dark='#065F46'
teal='#00796B'
blue='#1F4E79'
red='#B8334A'
orange='#C65D17'
slate='#475569'
W,H=869.156,379.026
def read(name):
    return list(csv.DictReader((ROOT/name).open()))
def graph():
    (ROOT/'figures').mkdir(exist_ok=True)
    f=plt.figure(figsize=(W/72,H/72),facecolor='white')
    a,b,c=[f.add_axes([x/W,1-337.699/H,w/W,277.2/H]) for x,w in [(37.56,227.61),(324.15,234.44),(617.58,245.81)]]
    for ax in [a,b,c]:
        ax.tick_params(labelsize=8.25,length=3.3,pad=3)
        ax.set_axisbelow(True)
        ax.grid(alpha=.78,color='#CBD5E1',ls=':',lw=.65,axis='y' if ax==c else 'both')
    def labels(ax,top,btm,ylab,title):
        x=np.linspace(0,1,6)
        ax.set(xlim=(0,1),xticks=x)
        ax.set_xlabel(btm,fontsize=9.35,weight='bold',color=navy)
        ax.set_ylabel(ylab,fontsize=9.25,weight='bold',color=navy,labelpad=4)
        ax2=ax.secondary_xaxis('top',functions=(lambda v:100-v,lambda v:100-v))
        ax2.set_xticks(100-x,labels=[f'{100-v:.1f}' for v in x])
        ax2.set_xlabel(top,fontsize=8.6,color=slate,labelpad=3)
        ax2.tick_params(labelsize=8.1,labelcolor=slate,length=3)
        ax.text(.5,1.183,title,fontsize=10.6,fontweight='bold',color=navy,ha='center',va='center',transform=ax.transAxes)
    labels(a,r'Two-qubit gate fidelity $F_C$ (%)',r'Serial two-qubit infidelity $\bar r_C=1-F_C$ (%)',
           r'Parallel $ZZ$ layer infidelity $r_A=1-F_A$ (%)','(a) Fidelity dominance region')
    a.set(ylim=(0,1),yticks=np.linspace(0,1,6))
    x=np.linspace(0,1,501)
    rc=.9*x/100
    # C.1. r_K=r_1=1e-4 reproduces the archived thresholds. Slope labels refer to negligible local error.
    r_local=1.e-4
    # h is set to 1 for exact synthesis, for which the analytic comparison is defined.
    def threshold(m,dep):
        return np.maximum(0,threshold_percent(rc,m,dep,r_local))
    d19,d14,p14=threshold(19,True),threshold(14,True),threshold(14,False)
    a.fill_between(x,0,p14,color='#FDE68A',alpha=.32)
    a.fill_between(x,p14,d14,color='#DBEAFE',alpha=.65)
    a.fill_between(x,d14,d19,color='#CCFBF1',alpha=.30)
    for y,cl,style,txt in [(d19,teal,'-.','19-CNOT Block-ZXZ, depolarizing'),(d14,blue,'-','14-CZ bound, depolarizing'),
                           (p14,orange,'-','14-CZ bound, worst-case Pauli'),(x,'#64748B','--',r'Equal error rate $r_A=\bar r_C$')]:
        a.plot(x,y,ls=style,lw=2 if cl!='#64748B' else 1.2,c=cl,label=txt)
    for u,v,rot,text,color in [(.28,.70,70,'2.375',teal),(.42,.79,63,'1.750',blue),(.53,.80,59,'1.556',orange),(.55,.51,49,'1.0',slate)]:
        a.text(u,v,r'$\kappa='+text+'$',ha='center',va='center',rotation=rot,color=color,fontsize=8,
               bbox=dict(fc='white',ec='none',alpha=.79,pad=.2))
    a.text(.76,.44,'CZZD dominance\n'+r'$F_->\overline{F}_m$',color='#9A3412',weight='bold',ha='center',
           va='center',fontsize=8,bbox=dict(boxstyle='round,pad=.24',fc='#FFFBEB',ec='#FBBF24',lw=.65))
    a.legend(loc='lower right',fontsize=6.65,framealpha=.96,labelspacing=.22,handlelength=2.2,handletextpad=.48)
    labels(b,r'Two-qubit baseline fidelity $1-p_2$ (%)',r'Two-qubit baseline error $p_2$ (%)',
           'Average state fidelity (%)','(b) Dual-platform fidelity scaling')
    b.set(ylim=(69.5,100.6),yticks=np.arange(70,101,5))
    curves=read('three/curves.csv')
    cold=read('neutral/curves.csv')
    mids={}
    for scheme,name,cl,acl,m1,m2 in [('qis','CZZD',green,blue,'o','^'),('zxz','Block-ZXZ',orange,red,'s','D')]:
        for platform,source in [('ion',curves),('atom',cold)]:
            vec=sorted((r for r in source if r['scheme']==scheme and float(r['p2'])>0),key=lambda r:float(r['p2']))
            X,Y,L,U=np.asarray([[100*float(r[k]) for r in vec] for k in ['p2','avg','lo95','hi95']])
            assert len(X)==22
            mids[(platform,scheme)]=Y[np.argmax(np.isclose(X,.5))]
            ision=(platform=='ion')
            b.fill_between(X,L,U,alpha=.18,color=cl if ision else acl,lw=0)
            if ision:
                b.plot(X,Y,color=cl,ls='-',marker=m1,markevery=[0,3,5,8,11,14,17,21],ms=3.45,lw=1.88,
                       label=f'{name}, trapped-ion',zorder=6)
            else:
                # Serial ion and atom fidelities nearly coincide. Interleave markers.
                b.plot(X,Y,ls=(0,(3.35,2.75)),lw=1.45,marker=m2,color=acl,mfc='white',ms=3.42,
                       markevery=[1,4,6,9,12,15,18,20] if scheme=='zxz' else [0,3,5,8,11,14,17,21],
                       label=f'{name}, neutral-atom',zorder=7)
    def pct(key):
        return 100*(1-(100-mids[key,'qis'])/(100-mids[key,'zxz']))
    b.annotate('',xy=(.5,mids['ion','qis']),xytext=(.5,mids['ion','zxz']),arrowprops=dict(arrowstyle='<->',lw=1.0,color=dark,shrinkA=0,shrinkB=0),zorder=9)
    b.annotate('$p_2 = 0.5\\%$  ·  less infidelity\n'+f"Trapped-ion   {pct('ion'):.2f}%\nNeutral-atom {pct('atom'):.2f}%",
               xy=(.5,92.7),xytext=(.565,98.85),va='top',
               fontsize=7.02,weight='bold',color=dark,bbox=dict(boxstyle='round,pad=.25',ec='#10B981',fc='#F0FDF4',lw=.65),
               arrowprops=dict(arrowstyle='->',color=dark,connectionstyle='arc3,rad=.10',lw=.95),zorder=12)
    b.legend(loc='lower left',fontsize=7.06,labelspacing=.23,framealpha=.97,handletextpad=.45)
    c.set_title(r'(c) Physical error breakdown at $p_2=0.5\%$',fontsize=10.6,weight='bold',color=navy,pad=22)
    c.set(ylim=(0,26.8),yticks=np.arange(0,26,5),xlim=(0,245.81))
    c.set_xlabel('Compilation scheme & entangling steps',fontsize=9.3,weight='bold',color=navy,labelpad=4)
    c.set_ylabel(r'Circuit infidelity $1-F_{\rm av}$ (%)',fontsize=9.25,weight='bold',color=navy)
    c.axvline(122.7,ls='--',c='#CBD5E1',lw=.95)
    xs=[23.66,58.78,93.90,151.54,186.65,221.77]
    c.set_xticks(xs,labels=['QSD\n20','ZXZ\n19','CZZD\n8']*2)
    for j,t in enumerate(c.get_xticklabels()):
        t.set(fontweight='bold',fontsize=8.15,color=dark if j%3==2 else navy)
    for xx,txt in [(59,'Trapped-ion\nmulti-tone Raman'),(187,'Neutral-atom\nwith control errors')]:
        c.text(xx,21.53,txt,ha='center',va='center',fontsize=7.65,weight='bold',color='#1E293B',
               bbox=dict(boxstyle='round,pad=.18',fc='#F8FAFC',ec='#CBD5E1',lw=.65))
    data={r['scheme']:r for r in read('three/ion_breakdown/summary.csv')}
    atoms={r['scheme']:r for r in read('neutral/breakdown.csv')}
    for key in ('qis','zxz'):
        assert abs(1-mids['atom',key]/100-float(atoms[key]['base']))<1e-11
        assert abs(1-mids['ion',key]/100-float(data[key]['vsz']))<1e-11
    colors=['#3B82F6','#F59E0B','#94A3B8']
    for j,x in enumerate(xs):
        k=['qsd','zxz','qis'][j%3]
        if j<3:
            r=data[k]
            heights=[100*float(r[y]) for y in ('phase','scattering')]
            interval=[100*float(r[y]) for y in ('vsz_lo95','vsz_hi95')]
            assert abs(sum(heights)-100*float(r['vsz']))<1e-8
        else:
            r=atoms[k]
            heights=[100*float(r[y]) for y in ('phase','decay','local')]
            if k!='qis':heights.append(100*float(r['shuttle']))
            interval=[100*float(r[y]) for y in ('with_local_lo95','with_local_hi95')]
            assert abs(sum(heights[:3])-100*float(r['with_local']))<1e-9
            assert abs(sum(heights)-100*float(r['with_move']))<1e-9
        total=0.
        for h,col in zip(heights,colors):
            c.bar(x,h,width=24.43,bottom=total,color=col,edgecolor=dark if k=='qis' else slate,
                  linewidth=1.25 if k=='qis' else .62,alpha=.88,zorder=3)
            total+=h
        c.errorbar(x,total,yerr=[[total-min(interval)],[max(interval)-total]],capsize=3,lw=.95,capthick=.85,c=navy,zorder=5)
        label=f'{total:.1f}%'
        offset=.42
        if len(heights)>3:
            c.bar(x,heights[-1],width=24.43,bottom=total,color='#FEE2E2',hatch='/////',edgecolor='#EF4444',linewidth=.82,ls='--')
            label+=f'\n+{heights[-1]:.2f} pp'
            offset+=heights[-1]
        if j==2:label+=f"\n−{pct('ion'):.0f}%"
        if j==5:
            gain=100*(1-float(atoms['qis']['with_local'])/float(atoms['zxz']['with_local']))
            label+=f'\n−{gain:.0f}%'
            offset+=.32
        c.text(x,total+offset,label,fontsize=7.55,ha='center',va='bottom',weight='bold' if k=='qis' else 'normal',color=dark if k=='qis' else '#334155')
    handles=[Patch(facecolor=co,ec=slate,lw=.6,alpha=.88,label=te) for co,te in zip(colors,
             ['Phase / pure dephasing','Raman scattering / atom decay','Local 1Q & echo pulses'])]
    handles.append(Patch(fc='#FEE2E2',ec='#EF4444',lw=.65,hatch='/////',label='AOD tweezer shuttling'))
    c.legend(handles=handles,ncol=2,loc='upper center',fontsize=6.4,columnspacing=.8,handlelength=1.2,
             handletextpad=.38,labelspacing=.27,framealpha=.96)
    for ext in ('pdf','png','svg'):
        f.savefig(ROOT/'figures'/('fig5_hardware_fidelity.'+ext),dpi=300,bbox_inches='tight',pad_inches=.08)
    plt.close(f)
if __name__=='__main__':graph()
