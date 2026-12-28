import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card

def weissSpanning {n : ℕ} (G : SimpleGraph (Fin n)) : Set (SimpleGraph (Fin n)) :=
  {H | H ≤ G}

def weissConnectedSpanning {n : ℕ} (G : SimpleGraph (Fin n)) : Set (SimpleGraph (Fin n)) :=
  {H | H ≤ G ∧ H.Connected}

def weissHalf {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  2 * (weissConnectedSpanning G).ncard = (weissSpanning G).ncard

def wishpool_target_prop : Prop :=
  {n : ℕ | 1 ≤ n ∧ ∃ G : SimpleGraph (Fin n), weissHalf G}.Infinite
