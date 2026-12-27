"""Dependency-closed representations of the same selected positive radicals.

Dropping unrelated roots is a representation operation. Every retained root
keeps its original positive branch and all of its predecessors. The primitive
base embedding is shared, and coefficient-mask renumbering is injective. No
formal nonzero value is used as a selected-nonzero decision.
"""
from fractions import Fraction
from .exact_quadratic_tower import SelectedQuadraticTower, TowerElement


def restrict_tower(source_tower, native_values, *, progress=None):
    """Return ``(local_tower, mapped_values, evidence)`` with only needed roots.

    ``native_values`` may contain native elements in lists, tuples and string-
    keyed dictionaries, with literal metadata. All elements must belong to the
    supplied source tower. Retained roots remain in their original order;
    existing exact selected-root exports are reused. The parent tower is not
    mutated, even if subsequent local arithmetic adds more roots.
    """
    if not isinstance(source_tower, SelectedQuadraticTower):
        raise TypeError('A selected positive source tower is required')
    required = set()
    def used_indices(coefficients):
        result = set()
        for mask, coefficient in enumerate(coefficients):
            if coefficient.is_zero():
                continue
            index = 0
            while mask:
                if mask & 1:
                    result.add(index)
                index += 1; mask >>= 1
        return result
    def collect(value):
        if isinstance(value, TowerElement):
            if value.tower is not source_tower:
                raise ValueError('A sub-tower cannot silently mix selected embeddings')
            required.update(used_indices(value.coefficients))
        elif isinstance(value, (list, tuple)):
            for item in value: collect(item)
        elif isinstance(value, dict):
            if any(not isinstance(key, str) for key in value):
                raise TypeError('Native sub-tower packet keys must be strings')
            for item in value.values(): collect(item)
        elif value is None or isinstance(value, (str, int, bool, Fraction)):
            return
        else:
            raise TypeError('Unsupported value in a native selected sub-tower packet')
    collect(native_values)
    if any(index >= len(source_tower.radicands) for index in required):
        raise ValueError('A native coordinate refers to an absent selected root')
    pending = list(required)
    while pending:
        index = pending.pop()
        dependencies = used_indices(source_tower.radicands[index])
        if any(dependency >= index for dependency in dependencies):
            raise ValueError('The selected radical definitions are not triangular')
        fresh = dependencies-required
        required.update(fresh); pending.extend(fresh)
    old_indices = sorted(required)
    mapping = {old: new for new, old in enumerate(old_indices)}
    local = SelectedQuadraticTower(source_tower.base, progress=progress)
    def map_coefficients(coefficients):
        terms = []
        largest = 0
        for old_mask, coefficient in enumerate(coefficients):
            if coefficient.is_zero():
                continue
            mask = old_mask; index = 0; new_mask = 0
            while mask:
                if mask & 1:
                    if index not in mapping:
                        raise ArithmeticError('A retained coordinate lost a radical dependency')
                    new_mask |= 1 << mapping[index]
                index += 1; mask >>= 1
            largest = max(largest, new_mask)
            terms.append((new_mask, coefficient))
        values = [local.zero_coefficient]*(1 << largest.bit_length())
        for mask, coefficient in terms:
            values[mask] = coefficient
        return local._trim(tuple(values))
    # The original constructor has already selected these nonnegative roots.
    # Re-index their exact defining equations; duplicate sign evaluation would
    # change no value and is not required for this representation operation.
    for new_index, old_index in enumerate(old_indices):
        radicand = map_coefficients(source_tower.radicands[old_index])
        if len(radicand) > 1 << new_index:
            raise ArithmeticError('A selected radical depends on a later local root')
        local.radicands.append(local._pad(radicand, 1 << new_index))
        local.names.append(source_tower.names[old_index])
    for cache_name in ('_exported_roots', '_raw_roots'):
        old_cache = getattr(source_tower, cache_name)
        copied = []
        for old_index in old_indices:
            if old_index >= len(old_cache):
                break
            copied.append(old_cache[old_index])
        setattr(local, cache_name, copied)
    def remap(value):
        if isinstance(value, TowerElement):
            # A square hint is an optional performance cache. Omitting it
            # preserves the exact polynomial value and selected embedding.
            return local._element(map_coefficients(value.coefficients))
        if isinstance(value, list): return [remap(item) for item in value]
        if isinstance(value, tuple): return tuple(remap(item) for item in value)
        if isinstance(value, dict): return {key: remap(item) for key, item in value.items()}
        return value
    mapped = remap(native_values)
    evidence = dict(
        method='dependency_closed_subtower_of_original_selected_positive_roots',
        original_positive_root_count=len(source_tower.radicands),
        retained_positive_root_count=len(old_indices),
        retained_original_root_indices=old_indices,
        original_relative_root_order_preserved=True,
        selected_positive_root_definitions_and_base_embedding_inherited=True,
        retained_definition_dependency_closure_checked=True,
        coefficient_mask_mapping_injective=True,
        formal_nonzero_not_used_as_selected_nonzero=True,
        duplicate_root_positivity_checks_performed=False,
        parent_tower_mutated=False, approximate_values_used=False)
    if progress is not None:
        progress('selected_tower_dependency_restriction_completed', evidence)
    return local, mapped, evidence
