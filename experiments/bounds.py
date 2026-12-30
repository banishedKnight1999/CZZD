"""Figure 5(a). Input is r_C as a fraction. Output is the signed threshold in percent."""


def threshold_percent(rc, m, depolarizing, local=1e-4):
    if depolarizing:
        bound = (12 + 60 * (1 - 4 * rc / 3) ** m) / 72
        return (
            100
            * 7
            / 8
            * (1 - ((bound - 1 / 8) / ((1 - 8 * local / 7) ** 9 * (1 - 1 / 8))) ** 0.125)
        )
    bound = (40 + 32 * (1 - 2.5 * rc) ** m) / 72
    return 100 * 8 / 9 * (1 - (bound / (1 - 1.5 * local) ** 27) ** 0.125)
