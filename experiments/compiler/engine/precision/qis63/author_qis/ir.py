"""Unchanged v17 structural validator. Only integer encoding is needed here."""
from .integer_io import integer_value


def validate_architecture(encoded,require_eight=True):
    layers=encoded['interaction_layers'];count=len(layers)
    if count>8 or (require_eight and count!=8):
        raise ValueError(f"Author architecture expected at most eight A instructions, got {count}")
    def is_one(c):
        return integer_value(c['numerators'][0])==integer_value(c['denominator']) and integer_value(c['numerators'][1])==0
    if count==8:
        if not is_one(layers[2][1]):raise ValueError("Source A3 edge13 is not exactly zero")
        if not is_one(layers[6][0]):raise ValueError("Source A7 edge12 is not exactly zero")
        control=encoded['local_layers'][4][0]
        if list(map(integer_value,control['numerators']))!=[integer_value(control['denominator']),0,0,0]:
            raise ValueError("Canonical middle-layer control gate K4.q1 is not exactly identity")
    return {'A_count':count,'source_A3_edge13_zero':count!=8 or is_one(layers[2][1]),
            'source_A7_edge12_zero':count!=8 or is_one(layers[6][0]),
            'canonical_K4_control_identity':True,
            'active_pair_factors':sum(not is_one(c) for layer in layers for c in layer)}
