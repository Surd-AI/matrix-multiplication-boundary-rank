"""Random access to one shell product. Returned coefficients are integers.

Surd AI. GPT-6.2 Astra contributed the compact formula and its verification.
"""
from boundary import boundary_rank


def factor(a, b, c, index):
    dims = (a,b,c)
    median = sorted(dims)[1]
    if not 0 <= index < boundary_rank(a,b,c):
        raise IndexError(index)

    def coord(leg, i, j):
        return j*(c+1)+i if leg == 2 else i*(dims[leg+1]+1)+j

    def node_form(leg, node):
        rows, cols = dims[leg], dims[(leg+1)%3]
        result = {coord(leg,rows,cols):1}
        i = node//2
        if i < min(median,rows):
            result[coord(leg,i,cols)] = 1
        for j in range(min(cols,(node+1)//2)):
            result[coord(leg,rows,j)] = -1
        return result

    node_count = 2*median+1
    if index < node_count:
        factors = [node_form(leg,index) for leg in range(3)]
        if index % 2:
            factors[0] = {key:-v for key,v in factors[0].items()}
        return tuple(factors)
    index -= node_count
    for leg, rows in enumerate(dims):
        after, before = (leg+1)%3, (leg+2)%3
        cols, remaining = dims[after], dims[before]
        if index >= rows*cols:
            index -= rows*cols
            continue
        i,j = divmod(index,cols)
        corrected = {coord(leg,i,j):1}
        if j < median and i < j:
            corrected[coord(leg,rows,j)] = 1
        if j < median and i == j:
            corrected.update({key:-v for key,v in node_form(leg,2*j+1).items()})
        factors = [None]*3
        factors[leg] = corrected
        factors[after] = {coord(after,j,remaining):1}
        factors[before] = {coord(before,remaining,i):1}
        return tuple(factors)

    leg = max(range(3),key=dims.__getitem__)
    after, before = (leg+1)%3, (leg+2)%3
    i = median+index
    factors = [None]*3
    factors[leg] = {coord(leg,i,dims[after]):1}
    factors[after] = {coord(after,dims[after],dims[before]):1}
    factors[before] = {coord(before,dims[before],i):1}
    return tuple(factors)
