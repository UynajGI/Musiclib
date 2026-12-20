import numpy as np


EXTRA = ('gaussian_nb', 'cart', 'logistic', 'mlp')


def tree(x, y, depth):
    totals = y.sum(0)
    size = len(x)
    best = float(totals @ totals / size)
    split = None
    if depth < 6 and size >= 8 and np.count_nonzero(totals) > 1:
        for column in range(x.shape[1]):
            order = np.argsort(x[:,column], kind='stable')
            values = x[order,column]
            left = np.cumsum(y[order],axis=0)[:-1]
            right = totals-left
            n = np.arange(1,size)
            gains = (left**2).sum(1)/n+(right**2).sum(1)/(size-n)
            gains[(values[1:]==values[:-1]) | (n<3) | (n>size-3)] = -np.inf
            i = int(gains.argmax())
            if gains[i] > best+1e-10:
                best = gains[i]
                split = column, float((values[i]+values[i+1])/2)
    if split is None:
        return dict(counts=totals.tolist())
    column, threshold = split
    mask = x[:,column] <= threshold
    return dict(column=column, threshold=threshold, left=tree(x[mask],y[mask],depth+1),
                right=tree(x[~mask],y[~mask],depth+1))


def train_extra(family, contexts, targets):
    x = np.asarray(contexts, float)
    labels, indices = np.unique(targets,return_inverse=True)
    y = np.eye(len(labels))[indices]
    model = dict(family=family, labels=labels.tolist())
    if family == 'cart':
        return dict(model, tree=tree(x,y,0))
    if family == 'gaussian_nb':
        groups = [x[indices==i] for i in range(len(labels))]
        return dict(model, prior=y.mean(0).tolist(), means=[a.mean(0).tolist() for a in groups],
                    variances=[(a.var(0)+.1).tolist() for a in groups])
    center, scale = x.mean(0), x.std(0).clip(.1)
    x = (x-center)/scale
    model.update(center=center.tolist(), scale=scale.tolist())
    hidden = family == 'mlp'
    width = 16 if hidden else x.shape[1]
    rng = np.random.default_rng(491)
    w = rng.normal(0,.2,(x.shape[1],width))
    b = np.zeros(width)
    out = rng.normal(0,.2,(width,len(labels))) if hidden else np.zeros((width,len(labels)))
    offset = np.zeros(len(labels))
    for _ in range(200):
        h = np.tanh(x @ w+b) if hidden else x
        z = h @ out+offset
        p = np.exp(z-z.max(1,keepdims=True))
        delta = (p/p.sum(1,keepdims=True)-y)/len(y)
        if hidden:
            gradient = (delta @ out.T)*(1-h*h)
            w -= .2*(x.T @ gradient+.001*w)
            b -= .2*gradient.sum(0)
        out -= .2*(h.T @ delta+.001*out)
        offset -= .2*delta.sum(0)
    if hidden:
        model.update(hidden=w.round(10).tolist(), bias=b.round(10).tolist())
    return dict(model, out=out.round(10).tolist(), offset=offset.round(10).tolist())


def votes_extra(model, row):
    family = model['family']
    if family == 'cart':
        node = model['tree']
        while 'counts' not in node:
            node = node['left' if row[node['column']] <= node['threshold'] else 'right']
        return dict(zip(model['labels'], node['counts'], strict=True))
    if family == 'gaussian_nb':
        v = np.asarray(model['variances'])
        z = np.log(model['prior'])-.5*(np.log(v)+(np.asarray(model['means'])-row)**2/v).sum(1)
    else:
        x = (np.asarray(row)-model['center'])/model['scale']
        if family == 'mlp':
            x = np.tanh(x @ model['hidden']+model['bias'])
        z = x @ model['out']+model['offset']
    return dict(zip(model['labels'], np.exp(z-z.max()), strict=True))
