"""Load the repository R4 implementation without modifying it."""
import sys, json
from pathlib import Path
from fractions import Fraction as F
from time import perf_counter as now
base=Path(__file__).resolve().parents[1]/'engine'
sys.path.insert(0,str(base/'fast'))
import accelerated, tape, quickrecovery, codec63, pipeline
from selector import lift
import targets
import mpmath as mp
