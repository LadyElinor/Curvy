"""Plot normalized ensemble powers from the archived analysis."""
import json
import matplotlib.pyplot as plt
import numpy as np
from pathlib import Path

root=Path('docs/fixed-phase')
r=json.loads((root/'results.json').read_text())
fig,ax=plt.subplots(1,3,figsize=(11,3.4),layout='constrained')
for model,label,color in [('boolean','Boolean gas','#087669'),('scalar','Scalar wave','#a24a0a')]:
    z=np.asarray(r[model]['screen_power'])/r[model]['center'][0]
    for j,(x,y) in enumerate([(np.arange(8)*45,z[:8,5]),(np.arange(-10,11,2),z[0]),(np.arange(-10,11,2),z[4])]):
        ax[j].plot(x,y,'o-' if model=='boolean' else 's--',label=label,color=color,ms=4)
for a,title in zip(ax,['Center vs. source phase','Screen at 0°','Screen at 180°']):
    a.set_title(title,loc='left')
    a.grid(alpha=.2)
    a.set_xlabel('Phase offset (degrees)' if a==ax[0] else 'Detector position y')
    a.spines[['top','right']].set_visible(False)
    a.set_ylim(-.08,1.1)
ax[0].set_xticks(np.arange(8)*45)
ax[0].set_ylabel('Power relative to center at 0°')
ax[0].legend(frameon=False)
fig.savefig(root/'response.png',dpi=120)
