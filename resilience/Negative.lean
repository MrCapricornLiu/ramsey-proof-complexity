module
public import EditGoal

/- Negative control for the comparator. This module is outside the proof. -/
public theorem BinaryRamsey.Paper.resilience :
    BinaryRamsey.Paper.ResilienceGoal → BinaryRamsey.Paper.ResilienceGoal := id
