"""Executable exact identity obligations for the constructive recovery."""


def require_zero(value,claim):
    if value!=0:
        raise ArithmeticError('Exact manuscript identity failed: '+claim)
    return True


def require_checks(checks,*,nonzero_fields=()):
    skipped=set(nonzero_fields)
    for claim,value in checks.items():
        if claim not in skipped:require_zero(value,claim)
    return {claim:True for claim in checks if claim not in skipped}


def require_matrix_equal(left,right,claim):
    if (left.rows,left.cols)!=(right.rows,right.cols):
        raise ArithmeticError('Exact matrix shape mismatch: '+claim)
    for i in range(left.rows):
        for j in range(left.cols):
            require_zero(left[i,j]-right[i,j],f'{claim}[{i},{j}]')
    return True
