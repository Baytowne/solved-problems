import Mathlib

/-!
# How many stacks?

Every vertex of a graph starts with one token. A move takes the whole stack of a vertex `u`
and puts it on a neighbour `v` that is not empty and is at least as high.
`acquisition G` is the smallest number of stacks that can be left (written at(G) in
H. Hocquard, "How many stacks?", arXiv 2612.32412).
-/

namespace Stacking
open Finset Function

/-! ## 1. The game -/

section Game
variable {V : Type*} [DecidableEq V]

/-- The heights after the whole stack of `u` has been put on top of `v`. -/
def shift (h : V → ℕ) (u v : V) : V → ℕ := update (update h v (h v + h u)) u 0

/-- A legal move: `u` and `v` are neighbours, `u` is not empty, `v` is at least as high. -/
def Move (G : SimpleGraph V) (h h' : V → ℕ) : Prop :=
  ∃ u v, G.Adj u v ∧ 0 < h u ∧ h u ≤ h v ∧ h' = shift h u v

/-- Positions that can be reached from "one token everywhere". -/
def Reachable (G : SimpleGraph V) (h : V → ℕ) : Prop :=
  Relation.ReflTransGen (Move G) (fun _ => 1) h

/-- The number of non-empty vertices. -/
def numStacks [Fintype V] (h : V → ℕ) : ℕ := #{v | h v ≠ 0}

/-- The total acquisition number at(G): the fewest stacks in any reachable position. -/
noncomputable def acquisition [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ h, Reachable G h ∧ numStacks h = k}

theorem shift_apply (h : V → ℕ) (u v w : V) :
    shift h u v w = if w = u then 0 else if w = v then h v + h u else h w := by
  simp [shift, update_apply]

variable [Fintype V] {G : SimpleGraph V}

/-- The minimum in the definition of `acquisition` is really attained. -/
theorem acquisition_attained (G : SimpleGraph V) :
    ∃ h, Reachable G h ∧ numStacks h = acquisition G :=
  Nat.sInf_mem (s := {k | ∃ h, Reachable G h ∧ numStacks h = k}) ⟨_, _, .refl, rfl⟩

theorem acquisition_le {h : V → ℕ} (hr : Reachable G h) : acquisition G ≤ numStacks h :=
  Nat.sInf_le ⟨h, hr, rfl⟩

/-- Every move removes exactly one stack. -/
theorem numStacks_move {h h' : V → ℕ} (m : Move G h h') : numStacks h' + 1 = numStacks h := by
  obtain ⟨u, v, huv, hu, hle, rfl⟩ := m
  have : (univ.filter fun w => shift h u v w ≠ 0) = (univ.filter fun w => h w ≠ 0).erase u := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_erase, shift_apply]
    split_ifs with h1 h2 <;> simp_all; omega
  unfold numStacks
  rw [this, card_erase_add_one (by simp; omega)]

/-- Playing on until no move is left never hurts, so it does not matter whether one counts
the stacks of all reachable positions or only of finished games, as the paper does. -/
theorem finished_game_attains (G : SimpleGraph V) :
    ∃ h, Reachable G h ∧ (∀ h', ¬ Move G h h') ∧ numStacks h = acquisition G := by
  obtain ⟨h, hr, hs⟩ := acquisition_attained G
  refine ⟨h, hr, fun h' m => ?_, hs⟩
  have := numStacks_move m
  have := acquisition_le (hr.tail m)
  omega

end Game

/-! ## 2. The boards

Cells are pairs (row, column) counted from 0. Two different cells are neighbours when the
step rule holds in one direction or the other. -/

abbrev Cell := ℕ × ℕ

/-- The graph on `V` whose cells are named by `name` and joined by the rule `step`. -/
def board {V : Type*} (name : V → Cell) (step : Cell → Cell → Prop) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (step (name u) (name v) ∨ step (name v) (name u))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Triangle: right neighbour; an upward cell (even column) also touches the cell below it. -/
def triStep (a b : Cell) : Prop :=
  (b.1 = a.1 ∧ b.2 = a.2 + 1) ∨ (a.2 % 2 = 0 ∧ b.1 = a.1 + 1 ∧ b.2 = a.2 + 1)

/-- Hexagonal cells in slanted coordinates: steps (1,0), (0,1), (1,-1) and their opposites. -/
def hexStep (a b : Cell) : Prop :=
  (b.1 = a.1 + 1 ∧ b.2 = a.2) ∨ (b.1 = a.1 ∧ b.2 = a.2 + 1) ∨ (b.1 = a.1 + 1 ∧ b.2 + 1 = a.2)

/-- A chess king: row and column both change by at most one. -/
def kingStep (a b : Cell) : Prop :=
  (a.1 ≤ b.1 + 1 ∧ b.1 ≤ a.1 + 1) ∧ (a.2 ≤ b.2 + 1 ∧ b.2 ≤ a.2 + 1)

/-- Equal or next to each other on a cycle of length `m`. -/
def wrapNear (m x y : ℕ) : Prop := x = y ∨ (x + 1) % m = y ∨ (y + 1) % m = x

/-- A chess king on a board whose opposite sides are glued. -/
def torusStep (m n : ℕ) (a b : Cell) : Prop := wrapNear m a.1 b.1 ∧ wrapNear n a.2 b.2

/-- Cells of the triangle: row `r` has `2r+1` cells. -/
abbrev TriCell (n : ℕ) := (r : Fin n) × Fin (2 * r.val + 1)

def triName {n : ℕ} (v : TriCell n) : Cell := (v.1.val, v.2.val)
def rectName {m n : ℕ} (v : Fin m × Fin n) : Cell := (v.1.val, v.2.val)

/-- The triangular grid of side `n` (n² cells). -/
def T (n : ℕ) : SimpleGraph (TriCell n) := board triName triStep
/-- The hexagonal parallelogram HP(m, n). -/
def HP (m n : ℕ) : SimpleGraph (Fin m × Fin n) := board rectName hexStep
/-- The m × n king grid. -/
def KRect (m n : ℕ) : SimpleGraph (Fin m × Fin n) := board rectName kingStep
/-- The n × n king grid. -/
abbrev K (n : ℕ) := KRect n n
/-- The m × n king torus. -/
def KT (m n : ℕ) : SimpleGraph (Fin m × Fin n) := board rectName (torusStep m n)

instance (a b : Cell) : Decidable (triStep a b) := by unfold triStep; infer_instance
instance (a b : Cell) : Decidable (hexStep a b) := by unfold hexStep; infer_instance
instance (a b : Cell) : Decidable (kingStep a b) := by unfold kingStep; infer_instance
instance (m x y : ℕ) : Decidable (wrapNear m x y) := by unfold wrapNear; infer_instance
instance (m n : ℕ) (a b : Cell) : Decidable (torusStep m n a b) := by
  unfold torusStep; infer_instance

theorem triName_injective {n : ℕ} : Injective (triName (n := n)) := by
  rintro ⟨⟨r, hr⟩, ⟨c, hc⟩⟩ ⟨⟨r', hr'⟩, ⟨c', hc'⟩⟩ h
  simp only [triName, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem rectName_injective {m n : ℕ} : Injective (rectName (m := m) (n := n)) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simpa [rectName, Fin.ext_iff] using h

theorem card_triCell (n : ℕ) : Fintype.card (TriCell n) = n * n := by
  simp only [Fintype.card_sigma, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun r => 2 * r + 1)]
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ih]; ring

/-! ## 3. A checker for lists of moves, and the proof that it can be trusted

All heights sit in ONE natural number `S`, written in base 256: digit `i` is the height of
cell number `i`. The Lean kernel is fast at arithmetic with big numbers, so a move costs a
few multiplications instead of a walk through a table. -/

/-- Digit `i` of `S` in base 256. -/
def digit (S i : ℕ) : ℕ := S / 256 ^ i % 256

/-- The number whose first `n` digits are all 1. -/
def ones : ℕ → ℕ
  | 0 => 0
  | n + 1 => ones n * 256 + 1

theorem digit_ones : ∀ n i, i < n → digit (ones n) i = 1
  | n + 1, 0, _ => by simp only [digit, ones]; omega
  | n + 1, i + 1, h => by
    have := digit_ones n i (by omega)
    rw [digit, ones, pow_succ', ← Nat.div_div_eq_div_mul,
      show (ones n * 256 + 1) / 256 = ones n by omega]
    exact this

/-- Adding `a` to digit `i` changes that digit and no other, if there is no carry. -/
theorem digit_add {S a i : ℕ} (hc : digit S i + a < 256) (j : ℕ) :
    digit (S + a * 256 ^ i) j = if j = i then digit S i + a else digit S j := by
  unfold digit at *
  have pos : ∀ k, 0 < 256 ^ k := fun k => by positivity
  rcases lt_trichotomy j i with h | rfl | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [ite_eq_right (by omega), show a * 256 ^ (j + d + 1) = (a * 256 ^ d * 256) * 256 ^ j by ring,
      Nat.add_mul_div_right _ _ (pos j), Nat.add_mul_mod_self_right]
  · rw [ite_eq_left rfl, Nat.add_mul_div_right _ _ (pos j)]
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [ite_eq_right (by omega), show 256 ^ (i + d + 1) = 256 ^ i * 256 * 256 ^ d by ring,
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (pos i)]
    congr 2
    omega

/-- Taking the whole digit `i` away leaves 0 there and changes no other digit. -/
theorem digit_clear (S i j : ℕ) :
    digit (S - digit S i * 256 ^ i) j = if j = i then 0 else digit S j := by
  have pos : 0 < 256 ^ i := by positivity
  have le : digit S i * 256 ^ i ≤ S :=
    (Nat.mul_le_mul_right _ (Nat.mod_le _ _)).trans (Nat.div_mul_le_self _ _)
  obtain ⟨R, hR⟩ := Nat.exists_eq_add_of_le' le
  have lt : digit S i < 256 := Nat.mod_lt _ (by norm_num)
  have zero : digit R i = 0 := by
    have : S / 256 ^ i = R / 256 ^ i + digit S i := by
      conv_lhs => rw [hR]
      exact Nat.add_mul_div_right _ _ pos
    unfold digit at *
    omega
  have key := digit_add (S := R) (a := digit S i) (i := i) (by omega) j
  rw [← hR] at key
  rw [show S - digit S i * 256 ^ i = R by omega]
  split_ifs with h
  · rw [h, zero]
  · rw [key, ite_eq_right h]

section Checker
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- What the checker has to know about a board. -/
structure Layout (G : SimpleGraph V) where
  /-- the name of a vertex as a (row, column) pair -/
  name : V → Cell
  rows : ℕ
  width : ℕ
  /-- the number of cells -/
  size : ℕ
  inside : Cell → Bool
  near : Cell → Cell → Bool
  name_injective : Injective name
  name_lt : ∀ v, (name v).1 < rows ∧ (name v).2 < width
  size_eq : Fintype.card V = size
  inside_name : ∀ p, inside p = true → ∃ v, name v = p
  near_adj : ∀ u v, near (name u) (name v) = true → G.Adj u v

variable {G : SimpleGraph V} (L : Layout G)

/-- The digit that stores the height of a cell. -/
def Layout.slot (p : Cell) : ℕ := p.1 * L.width + p.2

/-- Replays the moves (from, to), checking each one. -/
def Layout.run : List (Cell × Cell) → ℕ → Bool
  | [], _ => true
  | (a, b) :: rest, S =>
    L.inside a && L.inside b && L.near a b &&
    Nat.ble 1 (digit S (L.slot a)) && Nat.ble (digit S (L.slot a)) (digit S (L.slot b)) &&
    Nat.ble (digit S (L.slot b) + digit S (L.slot a)) 255 &&
    Layout.run rest (S - digit S (L.slot a) * 256 ^ L.slot a + digit S (L.slot a) * 256 ^ L.slot b)

/-- `accepts moves k`: all moves are legal from the start, and `k` stacks are left. -/
def Layout.accepts (moves : List (Cell × Cell)) (k : ℕ) : Bool :=
  L.run moves (ones (L.rows * L.width)) && Nat.beq (moves.length + k) L.size

omit [DecidableEq V] in
theorem Layout.slot_injective {u v : V} (h : L.slot (L.name u) = L.slot (L.name v)) : u = v := by
  have hu := L.name_lt u
  have hv := L.name_lt v
  have pos : 0 < L.width := by omega
  unfold Layout.slot at h
  have h2 := congrArg (· % L.width) h
  have h1 := congrArg (· / L.width) h
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu.2, Nat.mod_eq_of_lt hv.2] at h2
  simp only [Nat.mul_comm _ L.width, Nat.mul_add_div pos, Nat.div_eq_of_lt hu.2,
    Nat.div_eq_of_lt hv.2, Nat.add_zero] at h1
  exact L.name_injective (Prod.ext h1 h2)

theorem Layout.run_sound : ∀ (moves : List (Cell × Cell)) (S : ℕ) (h : V → ℕ),
    Reachable G h → (∀ v, digit S (L.slot (L.name v)) = h v) → L.run moves S = true →
    ∃ h', Reachable G h' ∧ numStacks h' + moves.length = numStacks h
  | [], _, h, hr, _, _ => ⟨h, hr, rfl⟩
  | (a, b) :: rest, S, h, hr, hS, ok => by
    simp only [Layout.run, Bool.and_eq_true, Nat.ble_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨ha, hb⟩, hn⟩, h1⟩, h2⟩, h3⟩, ok⟩ := ok
    obtain ⟨u, rfl⟩ := L.inside_name a ha
    obtain ⟨v, rfl⟩ := L.inside_name b hb
    have adj := L.near_adj u v hn
    have hvu : L.slot (L.name v) ≠ L.slot (L.name u) :=
      fun e => adj.ne (L.slot_injective e).symm
    have m : Move G h (shift h u v) := ⟨u, v, adj, by rw [← hS]; omega, by simpa [← hS], rfl⟩
    have hS' : ∀ w, digit (S - digit S (L.slot (L.name u)) * 256 ^ L.slot (L.name u)
        + digit S (L.slot (L.name u)) * 256 ^ L.slot (L.name v)) (L.slot (L.name w))
        = shift h u v w := by
      intro w
      rw [digit_add (by rw [digit_clear, ite_eq_right hvu]; omega), digit_clear, digit_clear,
        ite_eq_right hvu, shift_apply]
      by_cases hwu : w = u
      · subst hwu; simp [hvu.symm]
      · have : L.slot (L.name w) ≠ L.slot (L.name u) := fun e => hwu (L.slot_injective e)
        by_cases hwv : w = v
        · subst hwv; simp [hwu, hS]
        · have : L.slot (L.name w) ≠ L.slot (L.name v) := fun e => hwv (L.slot_injective e)
          simp [*]
    obtain ⟨h', hr', hc⟩ := Layout.run_sound rest _ _ (hr.tail m) hS' ok
    exact ⟨h', hr', by have := numStacks_move m; simp only [List.length_cons]; omega⟩

/-- **Soundness.** If the checker accepts a list of moves ending in `k` stacks, at(G) ≤ k. -/
theorem checker_sound {moves : List (Cell × Cell)} {k : ℕ} (ok : L.accepts moves k = true) :
    acquisition G ≤ k := by
  simp only [Layout.accepts, Bool.and_eq_true, Nat.beq_eq] at ok
  have start : ∀ v, digit (ones (L.rows * L.width)) (L.slot (L.name v)) = (fun _ => 1) v := by
    intro v
    obtain ⟨h1, h2⟩ := L.name_lt v
    refine digit_ones _ _ ?_
    unfold Layout.slot
    nlinarith
  obtain ⟨h', hr, hc⟩ := L.run_sound moves _ _ .refl start ok.1
  have all : numStacks (fun _ : V => 1) = L.size := by simp [numStacks, ← L.size_eq]
  exact (acquisition_le hr).trans (by omega)

end Checker

/-- The layout of a board given by a naming and a step rule. -/
def boardLayout {V : Type*} [Fintype V] (name : V → Cell) (step : Cell → Cell → Prop)
    [∀ a b, Decidable (step a b)] (rows width size : ℕ) (inside : Cell → Bool)
    (inj : Injective name) (lt : ∀ v, (name v).1 < rows ∧ (name v).2 < width)
    (size_eq : Fintype.card V = size) (ins : ∀ p, inside p = true → ∃ v, name v = p) :
    Layout (board name step) where
  name := name
  rows := rows
  width := width
  size := size
  inside := inside
  near a b := decide (step a b ∨ step b a) && !(Nat.beq a.1 b.1 && Nat.beq a.2 b.2)
  name_injective := inj
  name_lt := lt
  size_eq := size_eq
  inside_name := ins
  near_adj u v h := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff] at h
    refine ⟨?_, h.1⟩
    rintro rfl
    simp at h

def triLayout (n : ℕ) : Layout (T n) :=
  boardLayout triName triStep n (2 * n) (n * n) (fun p => Nat.blt p.1 n && Nat.ble p.2 (2 * p.1))
    triName_injective (fun v => ⟨v.1.2, by have := v.1.2; have := v.2.2; simp only [triName]; omega⟩)
    (card_triCell n) (fun p h => by
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
      exact ⟨⟨⟨p.1, h.1⟩, ⟨p.2, by simp only; omega⟩⟩, rfl⟩)

def rectLayout (m n : ℕ) (step : Cell → Cell → Prop) [∀ a b, Decidable (step a b)] :
    Layout (board (rectName (m := m) (n := n)) step) :=
  boardLayout rectName step m n (m * n) (fun p => Nat.blt p.1 m && Nat.blt p.2 n)
    rectName_injective (fun v => ⟨v.1.2, v.2.2⟩) (by simp) (fun p h => by
      simp only [Bool.and_eq_true, Nat.blt_eq] at h
      exact ⟨(⟨p.1, h.1⟩, ⟨p.2, h.2⟩), rfl⟩)

def hexLayout (m n : ℕ) : Layout (HP m n) := rectLayout m n hexStep
def kingLayout (m n : ℕ) : Layout (KRect m n) := rectLayout m n kingStep
def torusLayout (m n : ℕ) : Layout (KT m n) := rectLayout m n (torusStep m n)

/-! ## 4. Lower bounds: how high can a stack get? -/

section Lower
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

theorem tokens_shift (h : V → ℕ) {u v : V} (huv : u ≠ v) : ∑ w, shift h u v w = ∑ w, h w := by
  have key : ∀ w, shift h u v w + (if w = u then h u else 0)
      = h w + (if w = v then h u else 0) := by
    intro w
    rw [shift_apply]
    split_ifs with h1 h2 h2 <;> simp_all
  have := Finset.sum_congr (rfl : (univ : Finset V) = univ) fun w _ => key w
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at this
  omega

/-- No token is ever lost. -/
theorem tokens_reachable {h : V → ℕ} (hr : Reachable G h) : ∑ v, h v = Fintype.card V := by
  induction hr with
  | refl => simp
  | tail _ m ih => obtain ⟨u, v, a, _, _, rfl⟩ := m; rw [tokens_shift _ a.ne, ih]

/-- **Volume bound.** If no reachable stack is higher than `M`, at(G) ≥ ⌈|V| / M⌉. -/
theorem volume_bound {M : ℕ} (hM : ∀ h, Reachable G h → ∀ v, h v ≤ M) :
    ⌈(Fintype.card V : ℚ) / M⌉₊ ≤ acquisition G := by
  obtain ⟨h, hr, hs⟩ := acquisition_attained G
  have : Fintype.card V ≤ acquisition G * M := by
    rw [← tokens_reachable hr, ← hs, numStacks, ← sum_filter_ne_zero]
    simpa using sum_le_card_nsmul _ _ M fun v _ => hM h hr v
  rcases Nat.eq_zero_or_pos M with rfl | pos
  · simp
  · rw [Nat.ceil_le, div_le_iff₀ (by exact_mod_cast pos)]
    exact_mod_cast this

/-! ### Who moved where

`par u = some v` records that the stack of `u` was moved onto `v`. The children of `v`
are the vertices whose stacks `v` absorbed directly. -/

def children (par : V → Option V) (v : V) : Finset V := {u | par u = some v}

/-- Highest stack from `k` absorbed stacks when none of them exceeds 8: 1,2,4,8,16,24,32,... -/
def cap (k : ℕ) : ℕ := if k ≤ 3 then 2 ^ k else 8 * (k - 2)

/-- ⌈log₂ r⌉ -/
def clog (r : ℕ) : ℕ := if r ≤ 1 then 0 else Nat.log2 (r - 1) + 1

/-- The paper's L(P) (Lemma 2.9): the least number of children and grandchildren that a
stack of `P` tokens needs. For P = 2^m + r with 1 ≤ r ≤ 2^m it is m(m+1)/2 + 1 + ⌈log₂ r⌉. -/
def cost (P : ℕ) : ℕ :=
  if P ≤ 1 then 0 else
    let m := Nat.log2 (P - 1)
    m * (m + 1) / 2 + 1 + clog (P - 2 ^ m)

/-- The induction step of Lemma 2.9 for heights up to 69 (all we need), checked case by case. -/
theorem cost_step_small : ∀ a < 70, ∀ b < 70, 1 ≤ b → b ≤ a →
    cost (min (a + b) 69) ≤ cost a + (1 + clog b) := by decide +kernel

theorem cost_step {a b c : ℕ} (pos : 0 < b) (le : b ≤ a) (hc : b ≤ 2 ^ c) :
    cost (min (a + b) 69) ≤ cost (min a 69) + (1 + c) := by
  have h1 := cost_step_small (min a 69) (by omega) (min b 69) (by omega) (by omega) (by omega)
  rw [show min (min a 69 + min b 69) 69 = min (a + b) 69 by omega] at h1
  have h2 : clog (min b 69) ≤ c := by
    unfold clog
    split_ifs with h
    · omega
    · exact Nat.succ_le_of_lt ((Nat.log2_lt (by omega)).2 (by omega))
  omega

/-- What is true about the record `par` at every moment of a game. -/
structure History (G : SimpleGraph V) (h : V → ℕ) (par : V → Option V) : Prop where
  edge : ∀ u v, par u = some v → G.Adj u v
  gone : ∀ u, h u = 0 ↔ par u ≠ none
  doubling : ∀ v, h v ≤ 2 ^ #(children par v)
  capped : ∀ v, (∀ u ∈ children par v, #(children par u) ≤ 3) → h v ≤ cap #(children par v)
  crown : ∀ v, cost (min (h v) 69) ≤ ∑ u ∈ children par v, (1 + #(children par u))

theorem children_update {par : V → Option V} {u v : V} (hu : par u = none) (w : V) :
    children (update par u (some v)) w
      = if w = v then insert u (children par v) else children par w := by
  ext x
  by_cases hx : x = u
  · subst hx
    split_ifs with h
    · subst h; simp [children]
    · simp [children, hu, Ne.symm h]
  · split_ifs with h
    · subst h; simp [children, hx]
    · simp [children, hx]

theorem history_exists {h : V → ℕ} (hr : Reachable G h) : ∃ par, History G h par := by
  induction hr with
  | refl =>
    exact ⟨fun _ => none, by simp, by simp, by simp [children], by simp [children, cap],
      fun _ => by simp [children]; decide⟩
  | @tail h _ _ m ih =>
    obtain ⟨par, H⟩ := ih
    obtain ⟨u, v, adj, pos, le, rfl⟩ := m
    have hu : par u = none := by have := H.gone u; by_contra hc; have := this.2 hc; omega
    have hv : par v = none := by have := H.gone v; by_contra hc; have := this.2 hc; omega
    have hnew : u ∉ children par v := by simp [children, hu]
    have old : ∀ x w, x ∈ children par w → x ≠ v := by
      rintro x w hx rfl
      simp [children, hv] at hx
    refine ⟨update par u (some v), ?_, ?_, ?_, ?_, ?_⟩
    · intro x w hx
      by_cases hxu : x = u
      · subst hxu; simp at hx; exact hx ▸ adj
      · exact H.edge x w (by simpa [hxu] using hx)
    · intro w
      rw [shift_apply]
      by_cases hwu : w = u
      · simp [hwu]
      · by_cases hwv : w = v
        · subst hwv; simp [hwu, hv]; omega
        · simpa [hwu, hwv] using H.gone w
    · intro w
      rw [shift_apply, children_update hu]
      split_ifs with h1 h2
      · simp
      · simp
      · rw [card_insert_of_notMem hnew, pow_succ]
        have := H.doubling v
        omega
      · exact H.doubling w
    · intro w small
      rw [shift_apply]
      rw [children_update hu] at small ⊢
      split_ifs at small ⊢ with h1 h2
      · simp
      · simp
      · rw [card_insert_of_notMem hnew]
        have hc : #(children par u) ≤ 3 := by
          have := small u (mem_insert_self _ _)
          rwa [children_update hu, ite_eq_right adj.ne] at this
        have h8 : h u ≤ 8 := (H.doubling u).trans (Nat.pow_le_pow_right (by norm_num) hc)
        have hcap : h v ≤ cap #(children par v) := H.capped v fun x hx => by
          have := small x (mem_insert_of_mem hx)
          rwa [children_update hu, ite_eq_right (old x v hx)] at this
        generalize #(children par v) = k at hcap ⊢
        unfold cap at hcap ⊢
        rcases Nat.lt_or_ge k 3 with hk | hk
        · interval_cases k <;> simp at hcap ⊢ <;> omega
        · rcases Nat.lt_or_ge 3 k with hk' | hk'
          · rw [ite_eq_right (by omega)] at hcap ⊢; omega
          · obtain rfl : k = 3 := by omega
            simp at hcap ⊢; omega
      · exact H.capped w fun x hx => by
          have := small x hx
          rwa [children_update hu, ite_eq_right (old x w hx)] at this
    · intro w
      have same : ∀ z, ∑ x ∈ children par z, (1 + #(children (update par u (some v)) x))
          = ∑ x ∈ children par z, (1 + #(children par x)) := fun z =>
        sum_congr rfl fun x hx => by rw [children_update hu, ite_eq_right (old x z hx)]
      rw [shift_apply, children_update hu w]
      split_ifs with h1 h2
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · rw [sum_insert hnew, same, children_update hu, ite_eq_right adj.ne]
        have := cost_step pos le (H.doubling u)
        have := H.crown v
        omega
      · rw [same]; exact H.crown w

variable [DecidableRel G.Adj]

theorem children_subset {h : V → ℕ} {par : V → Option V} (H : History G h par) (v : V) :
    children par v ⊆ G.neighborFinset v := fun u hu => by
  simpa using (H.edge u v (by simpa [children] using hu)).symm

/-- **Doubling lemma.** A stack at `v` never holds more than 2^(degree of v) tokens. -/
theorem doubling_lemma {h : V → ℕ} (hr : Reachable G h) (v : V) : h v ≤ 2 ^ G.degree v := by
  obtain ⟨par, H⟩ := history_exists hr
  exact (H.doubling v).trans
    (Nat.pow_le_pow_right (by norm_num) (card_le_card (children_subset H v)))

/-- If every vertex has at most 6 neighbours, and every neighbour `u` of `v` has at most 3
neighbours besides `v` and the neighbours of `v`, then no stack exceeds 32.

Proof: with at most 5 children the doubling lemma gives 2^5. With 6 children all neighbours
of `v` moved onto `v`, so each of them absorbed at most 3 stacks and brought at most 8
tokens; the best sequence is then 1, 2, 4, 8, 16, 24, 32. -/
theorem stack_le_32 (deg : ∀ v, G.degree v ≤ 6)
    (outer : ∀ v u, G.Adj v u →
      #{x | G.Adj u x ∧ x ≠ v ∧ ¬ G.Adj v x} ≤ 3)
    {h : V → ℕ} (hr : Reachable G h) (v : V) : h v ≤ 32 := by
  obtain ⟨par, H⟩ := history_exists hr
  by_cases h0 : h v = 0
  · omega
  have sub := children_subset H v
  have c6 : #(children par v) ≤ 6 := (card_le_card sub).trans (deg v)
  rcases Nat.lt_or_ge #(children par v) 6 with lt | ge
  · exact (H.doubling v).trans (Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.lt_succ_iff.1 lt))
  · have all : children par v = G.neighborFinset v := eq_of_subset_of_card_le sub ((deg v).trans ge)
    have root : par v = none := by have := H.gone v; by_contra hc; exact h0 (this.2 hc)
    have := H.capped v fun u hu => by
      refine (card_le_card fun x hx => ?_).trans (outer v u (by rw [all] at hu; simpa using hu))
      have px : par x = some u := by simpa [children] using hx
      have ux : G.Adj u x := (H.edge x u px).symm
      refine mem_filter.2 ⟨mem_univ _, ux, ?_, fun vx => ?_⟩
      · rintro rfl; simp [root] at px
      · have : x ∈ children par v := by rw [all]; simpa using vx
        have pv : par x = some v := by simpa [children] using this
        rw [px] at pv
        have huv : u = v := by simpa using pv
        rw [all, huv] at hu
        simp at hu
    rwa [show #(children par v) = 6 by omega] at this

/-- **Crown budget** (Proposition 2.10 of the paper). If at most 24 vertices lie one or two
steps away from any vertex, then no stack exceeds 68. -/
theorem stack_le_68
    (ball : ∀ v, #{x | x ≠ v ∧ (G.Adj v x ∨ ∃ u, G.Adj v u ∧ G.Adj u x)} ≤ 24)
    {h : V → ℕ} (hr : Reachable G h) (v : V) : h v ≤ 68 := by
  obtain ⟨par, H⟩ := history_exists hr
  by_cases h0 : h v = 0
  · omega
  have root : par v = none := by have := H.gone v; by_contra hc; exact h0 (this.2 hc)
  have mem : ∀ {x w}, x ∈ children par w ↔ par x = some w := by simp [children]
  have irr : ∀ w, par w ≠ some w := fun w hw => (H.edge w w hw).ne rfl
  have count : ∑ u ∈ children par v, (1 + #(children par u)) ≤ 24 := by
    refine le_trans (le_of_eq ?_) ((card_le_card (s := (children par v).biUnion
      fun u => insert u (children par u)) ?_).trans (ball v))
    · rw [card_biUnion]
      · refine sum_congr rfl fun u _ => ?_
        rw [card_insert_of_notMem fun hu => irr u (mem.1 hu), add_comm]
      · intro a ha b hb hab
        have ha := mem.1 ha
        have hb := mem.1 hb
        refine disjoint_left.2 fun x hx hx' => ?_
        simp only [mem_insert, mem] at hx hx'
        rcases hx with rfl | hx <;> rcases hx' with rfl | hx'
        · exact hab rfl
        · rw [ha, Option.some.injEq] at hx'; exact irr v (by rwa [← hx'] at hb)
        · rw [hb, Option.some.injEq] at hx; exact irr v (by rwa [← hx] at ha)
        · exact hab (by rw [hx] at hx'; exact Option.some.inj hx')
    · intro x hx
      simp only [mem_biUnion, mem_insert, mem] at hx
      obtain ⟨u, hu, hx⟩ := hx
      have uv := (H.edge u v hu).symm
      refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
      · rintro rfl
        rcases hx with rfl | hx
        · exact irr _ hu
        · simp [root] at hx
      · rcases hx with rfl | hx
        · exact .inl uv
        · exact .inr ⟨u, uv, (H.edge x u hx).symm⟩
  have := (H.crown v).trans count
  by_contra big
  rw [show min (h v) 69 = 69 by omega] at this
  exact absurd this (by decide +kernel)

end Lower

/-! ### The boards -/

instance {V : Type*} [DecidableEq V] (name : V → Cell) (step : Cell → Cell → Prop)
    [∀ a b, Decidable (step a b)] : DecidableRel (board name step).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ _))
instance (n : ℕ) : DecidableRel (T n).Adj := by unfold T; infer_instance
instance (m n : ℕ) : DecidableRel (HP m n).Adj := by unfold HP; infer_instance
instance (m n : ℕ) : DecidableRel (KRect m n).Adj := by unfold KRect; infer_instance
instance (m n : ℕ) : DecidableRel (KT m n).Adj := by unfold KT; infer_instance

theorem triangle_degree (n : ℕ) (v : TriCell n) : (T n).degree v ≤ 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let p := triName v
  refine (card_le_card_of_injOn (t := {(p.1, p.2 + 1), (p.1, p.2 - 1),
    if p.2 % 2 = 0 then (p.1 + 1, p.2 + 1) else (p.1 - 1, p.2 - 1)}) triName ?_
    triName_injective.injOn).trans card_le_three
  intro w hw
  have hw : (T n).Adj v w := by simpa using hw
  obtain ⟨-, h⟩ := hw
  simp only [triStep] at h
  simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, p]
  split_ifs <;> simp only [Prod.ext_iff] <;> omega

/-- No stack on the triangular grid exceeds 8 tokens. -/
theorem triangle_stack_le_8 {n : ℕ} {h : TriCell n → ℕ} (hr : Reachable (T n) h)
    (v : TriCell n) : h v ≤ 8 :=
  (doubling_lemma hr v).trans (Nat.pow_le_pow_right (n := 2) (by norm_num) (triangle_degree n v))

/-- at(T n) ≥ ⌈n² / 8⌉. -/
theorem triangle_lower_bound (n : ℕ) : ⌈((n * n : ℕ) : ℚ) / (8 : ℕ)⌉₊ ≤ acquisition (T n) := by
  simpa only [card_triCell] using volume_bound (G := T n) (M := 8)
    fun _ hr v => triangle_stack_le_8 hr v

/-- The six steps of the hexagonal grid. -/
def hexSteps : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)}

/-- The step from one cell to another. -/
def offset {m n : ℕ} (u v : Fin m × Fin n) : ℤ × ℤ :=
  ((v.1.val : ℤ) - u.1.val, (v.2.val : ℤ) - u.2.val)

theorem offset_injective {m n : ℕ} (u : Fin m × Fin n) : Injective (offset u) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simp only [offset, Prod.mk.injEq] at h
  simp only [Prod.mk.injEq, Fin.ext_iff]
  omega

theorem hex_adj_iff {m n : ℕ} (u v : Fin m × Fin n) :
    (HP m n).Adj u v ↔ offset u v ∈ hexSteps := by
  simp only [HP, board, hexStep, rectName, hexSteps, offset, mem_insert, mem_singleton,
    Prod.ext_iff, ne_eq, Fin.ext_iff]
  omega

theorem hex_degree (m n : ℕ) (v : Fin m × Fin n) : (HP m n).degree v ≤ 6 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact card_le_card_of_injOn (t := hexSteps) (offset v)
    (fun w hw => (hex_adj_iff v w).1 (by simpa using hw)) (offset_injective v).injOn

theorem hex_outer (m n : ℕ) (v u : Fin m × Fin n) (hvu : (HP m n).Adj v u) :
    #{x | (HP m n).Adj u x ∧ x ≠ v ∧ ¬ (HP m n).Adj v x} ≤ 3 := by
  have three : ∀ d ∈ hexSteps, #{e ∈ hexSteps | d + e ≠ 0 ∧ d + e ∉ hexSteps} ≤ 3 := by decide
  refine le_trans ?_ (three _ ((hex_adj_iff v u).1 hvu))
  refine card_le_card_of_injOn (offset u) (fun x hx => ?_) (offset_injective u).injOn
  have hx := (mem_filter.1 hx).2
  have sum : offset v u + offset u x = offset v x := by simp [offset]
  refine mem_filter.2 ⟨(hex_adj_iff u x).1 hx.1, ?_, ?_⟩
  · rw [sum]
    intro h0
    exact hx.2.1 (offset_injective v (h0.trans (by simp [offset]; rfl)))
  · rw [sum]
    exact fun h => hx.2.2 ((hex_adj_iff v x).2 h)

/-- No stack on a hexagonal parallelogram exceeds 32 tokens. -/
theorem hexagon_stack_le_32 {m n : ℕ} {h : Fin m × Fin n → ℕ} (hr : Reachable (HP m n) h)
    (v : Fin m × Fin n) : h v ≤ 32 :=
  stack_le_32 (hex_degree m n) (hex_outer m n) hr v

/-- at(HP(m, n)) ≥ ⌈mn / 32⌉. -/
theorem hexagon_lower_bound (m n : ℕ) :
    ⌈((m * n : ℕ) : ℚ) / (32 : ℕ)⌉₊ ≤ acquisition (HP m n) := by
  have := volume_bound (G := HP m n) (M := 32) fun _ hr v => hexagon_stack_le_32 hr v
  simpa only [Fintype.card_prod, Fintype.card_fin] using this

/-- The 24 cells one or two king steps away. -/
def kingBall : Finset (ℤ × ℤ) := (Icc (-2) 2 ×ˢ Icc (-2) 2).erase (0, 0)

theorem king_ball (m n : ℕ) (v : Fin m × Fin n) :
    #{x | x ≠ v ∧ ((KRect m n).Adj v x ∨ ∃ u, (KRect m n).Adj v u ∧ (KRect m n).Adj u x)}
      ≤ 24 := by
  refine (card_le_card_of_injOn (t := kingBall) (offset v) (fun x hx => ?_)
    (offset_injective v).injOn).trans (by decide)
  obtain ⟨ne, hx⟩ := (mem_filter.1 hx).2
  have ne : offset v x ≠ (0, 0) := fun h => ne (offset_injective v (h.trans (by simp [offset])))
  refine mem_coe.2 (mem_erase.2 ⟨ne, mem_product.2 ?_⟩)
  simp only [KRect, board, kingStep, rectName] at hx
  simp only [offset, mem_Icc]
  rcases hx with ⟨-, h⟩ | ⟨u, ⟨-, h⟩, ⟨-, h'⟩⟩ <;> omega

/-- One step on a cycle, written with a whole number `a` between -1 and 1. -/
theorem wrap_step {m x y : ℕ} (h : wrapNear m x y ∨ wrapNear m y x) :
    ∃ a : ℤ, -1 ≤ a ∧ a ≤ 1 ∧ (m : ℤ) ∣ x + a - y := by
  have key : ∀ x y : ℕ, (x + 1) % m = y → (m : ℤ) ∣ x + 1 - y := by
    rintro x y rfl
    refine ⟨((x + 1) / m : ℕ), ?_⟩
    push_cast
    have : ((x : ℤ) + 1) = m * ((x + 1) / m) + (x + 1) % m := (Int.mul_ediv_add_emod _ _).symm
    linarith
  have back : ∀ x y : ℕ, (x + 1) % m = y → (m : ℤ) ∣ y + (-1) - x := fun x y h => by
    have := (key x y h).neg_right
    rwa [show -((x : ℤ) + 1 - y) = y + (-1) - x by ring] at this
  rcases h with (rfl | h | h) | (rfl | h | h)
  · exact ⟨0, by norm_num, by norm_num, by simp⟩
  · exact ⟨1, by norm_num, by norm_num, key _ _ h⟩
  · exact ⟨-1, by norm_num, by norm_num, back _ _ h⟩
  · exact ⟨0, by norm_num, by norm_num, by simp⟩
  · exact ⟨-1, by norm_num, by norm_num, back _ _ h⟩
  · exact ⟨1, by norm_num, by norm_num, key _ _ h⟩

theorem torus_step {m n : ℕ} {u v : Fin m × Fin n} (h : (KT m n).Adj u v) :
    ∃ a b : ℤ, (-1 ≤ a ∧ a ≤ 1 ∧ -1 ≤ b ∧ b ≤ 1) ∧
      (m : ℤ) ∣ u.1.val + a - v.1.val ∧ (n : ℤ) ∣ u.2.val + b - v.2.val := by
  obtain ⟨-, h⟩ := h
  simp only [torusStep, rectName] at h
  obtain ⟨a, a1, a2, ha⟩ := wrap_step (h.imp And.left And.left)
  obtain ⟨b, b1, b2, hb⟩ := wrap_step (h.imp And.right And.right)
  exact ⟨a, b, ⟨a1, a2, b1, b2⟩, ha, hb⟩

theorem torus_ball (m n : ℕ) (v : Fin m × Fin n) :
    #{x | x ≠ v ∧ ((KT m n).Adj v x ∨ ∃ u, (KT m n).Adj v u ∧ (KT m n).Adj u x)} ≤ 24 := by
  have num_inj : Injective fun x : Fin m × Fin n => ((x.1.val : ℤ), (x.2.val : ℤ)) := by
    intro x y h
    simp only [Prod.mk.injEq, Nat.cast_inj] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  have back : ∀ {k : ℕ} (i j : Fin k) (a : ℤ), (k : ℤ) ∣ i.val + a - j.val →
      (i.val + a) % k = j.val := fun {k} i j a h => by
    rw [(Int.emod_emod_of_dvd _ (dvd_refl _)).symm, Int.emod_emod_of_dvd _ (dvd_refl _),
      Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h)]
    exact Int.emod_eq_of_lt (by omega) (by have := j.2; omega)
  refine (card_le_card_of_injOn (t := kingBall.image fun e : ℤ × ℤ =>
    (((v.1.val : ℤ) + e.1) % m, ((v.2.val : ℤ) + e.2) % n)) _ (fun x hx => ?_)
    num_inj.injOn).trans (card_image_le.trans (by decide))
  obtain ⟨ne, hx⟩ := (mem_filter.1 hx).2
  have two : ∃ a b : ℤ, (-2 ≤ a ∧ a ≤ 2 ∧ -2 ≤ b ∧ b ≤ 2) ∧
      (m : ℤ) ∣ v.1.val + a - x.1.val ∧ (n : ℤ) ∣ v.2.val + b - x.2.val := by
    rcases hx with h | ⟨u, h, h'⟩
    · obtain ⟨a, b, r, ha, hb⟩ := torus_step h
      exact ⟨a, b, by omega, ha, hb⟩
    · obtain ⟨a, b, r, ha, hb⟩ := torus_step h
      obtain ⟨a', b', r', ha', hb'⟩ := torus_step h'
      refine ⟨a + a', b + b', by omega, ?_, ?_⟩
      · convert dvd_add ha ha' using 1; ring
      · convert dvd_add hb hb' using 1; ring
  obtain ⟨a, b, r, ha, hb⟩ := two
  refine mem_coe.2 (mem_image.2 ⟨(a, b), mem_erase.2 ⟨?_, ?_⟩,
    Prod.ext (back _ _ _ ha) (back _ _ _ hb)⟩)
  · intro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have h1 := back _ _ _ ha
    have h2 := back _ _ _ hb
    rw [add_zero, Int.emod_eq_of_lt (by omega) (by have := v.1.2; omega)] at h1
    rw [add_zero, Int.emod_eq_of_lt (by omega) (by have := v.2.2; omega)] at h2
    exact ne (num_inj (Prod.ext h1.symm h2.symm))
  · exact mem_product.2 ⟨mem_Icc.2 ⟨r.1, r.2.1⟩, mem_Icc.2 r.2.2⟩

/-- at(K(m, n)) ≥ ⌈mn / 68⌉. (The paper proves 66, by a longer argument.) -/
theorem king_lower_bound (m n : ℕ) :
    ⌈((m * n : ℕ) : ℚ) / (68 : ℕ)⌉₊ ≤ acquisition (KRect m n) := by
  have := volume_bound (G := KRect m n) (M := 68) fun _ hr v => stack_le_68 (king_ball m n) hr v
  simpa only [Fintype.card_prod, Fintype.card_fin] using this

/-- at(KT(m, n)) ≥ ⌈mn / 68⌉. (The paper proves 66, by a longer argument.) -/
theorem torus_lower_bound (m n : ℕ) :
    ⌈((m * n : ℕ) : ℚ) / (68 : ℕ)⌉₊ ≤ acquisition (KT m n) := by
  have := volume_bound (G := KT m n) (M := 68) fun _ hr v => stack_le_68 (torus_ball m n) hr v
  simpa only [Fintype.card_prod, Fintype.card_fin] using this

/-! ## 4b. No stack on a king board exceeds 66 (the paper's Theorem 4.2, shorter proof)

Suppose a stack at `v` holds N ≥ 67 tokens. Building it needs 24 cells at distance 1 or 2 from
`v`, and there are only 24, so all of them are used up as children or grandchildren of `v`.
If every stack put on `v` had at most 30 tokens, 25 cells would be needed; so some child `B`
brought at least 31. Building `B` needs at least 10 grandchildren of `B`. They lie outside the
5 × 5 square around `v` and within two steps of `B`: only 9 cells. -/

section SixtySix
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

/-- Cells needed to build a stack of `x` tokens when no absorbed stack exceeds 30. -/
def smallCost (x : ℕ) : ℕ :=
  [0, 0, 1, 2, 3, 4, 5, 6, 6, 7, 8, 9, 9, 10, 10, 10, 10, 11, 12, 13, 13, 14, 14, 14, 14, 15, 15,
   15, 15, 15, 15, 15, 15, 16, 17, 18, 18, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21,
   21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 23, 24, 24, 25, 25, 25].getD x 0

theorem smallCost_step : ∀ a < 70, ∀ b < 31, 1 ≤ b → b ≤ a →
    smallCost (min (a + b) 69) ≤ smallCost a + (1 + clog b) := by decide +kernel

/-- The record of a game with sizes: `sz u` is the height `u` had when it moved, or has now. -/
structure SizedHistory (G : SimpleGraph V) (h : V → ℕ) (par : V → Option V) (sz : V → ℕ) : Prop where
  edge : ∀ u v, par u = some v → G.Adj u v
  gone : ∀ u, h u = 0 ↔ par u ≠ none
  live : ∀ u, par u = none → sz u = h u
  doubling : ∀ v, sz v ≤ 2 ^ #(children par v)
  half : ∀ u v, par u = some v → 2 * sz u ≤ sz v
  crown : ∀ v, cost (min (sz v) 69) ≤ ∑ u ∈ children par v, (1 + clog (sz u))
  small : ∀ v, (∀ u ∈ children par v, sz u ≤ 30) →
    smallCost (min (sz v) 69) ≤ ∑ u ∈ children par v, (1 + clog (sz u))

theorem sizedHistory_exists {h : V → ℕ} (hr : Reachable G h) : ∃ par sz, SizedHistory G h par sz := by
  induction hr with
  | refl =>
    exact ⟨fun _ => none, fun _ => 1, by simp, by simp, by simp, by simp [children], by simp,
      fun _ => by simp [children]; decide, fun _ => by simp [children]; decide⟩
  | @tail h _ _ m ih =>
    obtain ⟨par, sz, H⟩ := ih
    obtain ⟨u, v, adj, pos, le, rfl⟩ := m
    have hu : par u = none := by have := H.gone u; by_contra hc; have := this.2 hc; omega
    have hv : par v = none := by have := H.gone v; by_contra hc; have := this.2 hc; omega
    have su := H.live u hu
    have sv := H.live v hv
    have hnew : u ∉ children par v := by simp [children, hu]
    have old : ∀ x w, x ∈ children par w → x ≠ v := by
      rintro x w hx rfl
      simp [children, hv] at hx
    have same : ∀ w, ∑ x ∈ children par w, (1 + clog (update sz v (h v + h u) x))
        = ∑ x ∈ children par w, (1 + clog (sz x)) := fun w =>
      sum_congr rfl fun x hx => by rw [update_of_ne (old x w hx)]
    refine ⟨update par u (some v), update sz v (h v + h u), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x w hx
      by_cases hxu : x = u
      · subst hxu; simp at hx; exact hx ▸ adj
      · exact H.edge x w (by simpa [hxu] using hx)
    · intro w
      rw [shift_apply]
      by_cases hwu : w = u
      · simp [hwu]
      · by_cases hwv : w = v
        · subst hwv; simp [hwu, hv]; omega
        · simpa [hwu, hwv] using H.gone w
    · intro w hw
      have hwu : w ≠ u := by rintro rfl; simp at hw
      rw [shift_apply, ite_eq_right hwu]
      by_cases hwv : w = v
      · subst hwv; simp
      · rw [update_of_ne hwv, ite_eq_right hwv]
        exact H.live w (by simpa [hwu] using hw)
    · intro w
      rw [children_update hu]
      by_cases hwv : w = v
      · subst hwv
        rw [ite_eq_left rfl, update_self, card_insert_of_notMem hnew, pow_succ]
        have := H.doubling w
        omega
      · rw [ite_eq_right hwv, update_of_ne hwv]; exact H.doubling w
    · intro x w hx
      by_cases hxu : x = u
      · subst hxu
        simp at hx
        subst hx
        rw [update_self, update_of_ne adj.ne]
        omega
      · have hx' : par x = some w := by simpa [hxu] using hx
        have hxv : x ≠ v := fun e => by rw [e, hv] at hx'; cases hx'
        have := H.half x w hx'
        rw [update_of_ne hxv]
        by_cases hwv : w = v
        · subst hwv; rw [update_self]; omega
        · rwa [update_of_ne hwv]
    · intro w
      rw [children_update hu]
      by_cases hwv : w = v
      · subst hwv
        rw [ite_eq_left rfl, sum_insert hnew, same, update_self, update_of_ne adj.ne]
        have c1 := H.crown w
        have c2 := cost_step (a := h w) (b := h u) (c := clog (h u)) pos le (by
          unfold clog
          split_ifs with h1
          · omega
          · have := Nat.lt_log2_self (n := h u - 1); omega)
        rw [sv] at c1
        rw [su]
        omega
      · rw [ite_eq_right hwv, same, update_of_ne hwv]; exact H.crown w
    · intro w hs
      rw [children_update hu] at hs ⊢
      by_cases hwv : w = v
      · subst hwv
        rw [ite_eq_left rfl] at hs ⊢
        rw [sum_insert hnew, same, update_self, update_of_ne adj.ne]
        have c1 := H.small w fun x hx => by
          have := hs x (mem_insert_of_mem hx)
          rwa [update_of_ne (old x w hx)] at this
        have b30 := hs u (mem_insert_self _ _)
        rw [update_of_ne adj.ne, su] at b30
        have c2 := smallCost_step (min (h w) 69) (by omega) (h u) (by omega) (by omega) (by omega)
        rw [show min (min (h w) 69 + h u) 69 = min (h w + h u) 69 by omega] at c2
        rw [sv] at c1
        rw [su]
        omega
      · rw [ite_eq_right hwv] at hs ⊢
        rw [same, update_of_ne hwv]
        exact H.small w fun x hx => by
          have := hs x hx
          rwa [update_of_ne (old x w hx)] at this

theorem clog_le {r c : ℕ} (h : r ≤ 2 ^ c) : clog r ≤ c := by
  unfold clog
  split_ifs with h1
  · omega
  · exact Nat.succ_le_of_lt ((Nat.log2_lt (by omega)).2 (by omega))

/-- Different vertices have different children. -/
theorem children_disjoint (par : V → Option V) {s : Set V} : s.PairwiseDisjoint (children par) := by
  intro a _ b _ hab
  refine disjoint_left.2 fun x hx hx' => hab ?_
  simp only [children, mem_filter, mem_univ, true_and] at hx hx'
  rw [hx] at hx'
  exact Option.some.inj hx'

theorem cost_facts : (∀ n < 69, 67 ≤ n → 24 ≤ cost n ∧ 25 ≤ smallCost n) ∧ cost 69 = 25 ∧
    ∀ s < 35, 31 ≤ s → clog s + 10 ≤ cost s := by decide +kernel

/-- Within two steps of a neighbour of the centre, at most 9 cells lie outside the 5 × 5 square. -/
theorem nine_cells : ∀ β ∈ (Icc (-1) 1 ×ˢ Icc (-1) 1 : Finset (ℤ × ℤ)),
    #{y ∈ (Icc (-3) 3 ×ˢ Icc (-3) 3 : Finset (ℤ × ℤ)) | (β.1 - 2 ≤ y.1 ∧ y.1 ≤ β.1 + 2 ∧
      β.2 - 2 ≤ y.2 ∧ y.2 ≤ β.2 + 2) ∧ ¬ (-2 ≤ y.1 ∧ y.1 ≤ 2 ∧ -2 ≤ y.2 ∧ y.2 ≤ 2)} ≤ 9 := by
  decide +kernel

end SixtySix

theorem king_offset {m n : ℕ} {u v : Fin m × Fin n} (h : (KRect m n).Adj u v) (w : Fin m × Fin n) :
    (offset w u).1 - 1 ≤ (offset w v).1 ∧ (offset w v).1 ≤ (offset w u).1 + 1 ∧
    (offset w u).2 - 1 ≤ (offset w v).2 ∧ (offset w v).2 ≤ (offset w u).2 + 1 := by
  simp only [KRect, board, kingStep, rectName] at h
  simp only [offset]
  omega

/-- **Theorem 4.2 of the paper.** A stack on a king board never holds more than 66 tokens. -/
theorem king_stack_le_66 {m n : ℕ} {h : Fin m × Fin n → ℕ} (hr : Reachable (KRect m n) h)
    (v : Fin m × Fin n) : h v ≤ 66 := by
  obtain ⟨par, sz, H⟩ := sizedHistory_exists hr
  by_contra big
  have root : par v = none := by have := H.gone v; by_contra hc; have := this.2 hc; omega
  have hsv := H.live v root
  have mem : ∀ {x w}, x ∈ children par w ↔ par x = some w := by simp [children]
  have irr : ∀ w, par w ≠ some w := fun w hw => (H.edge w w hw).ne rfl
  have off0 : offset v v = (0, 0) := by simp [offset]
  -- W: all children and grandchildren of v
  let W := (children par v).biUnion fun u => insert u (children par u)
  have memW : ∀ x, x ∈ W ↔ ∃ u, par u = some v ∧ (x = u ∨ par x = some u) := by
    intro x; simp [W, mem]
  have cardW : #W = ∑ u ∈ children par v, (1 + #(children par u)) := by
    simp only [W]
    rw [card_biUnion]
    · refine sum_congr rfl fun u _ => ?_
      rw [card_insert_of_notMem fun hu => irr u (mem.1 hu), add_comm]
    · intro a ha b hb hab
      have ha := mem.1 ha
      have hb := mem.1 hb
      refine disjoint_left.2 fun x hx hx' => ?_
      simp only [mem_insert, mem] at hx hx'
      rcases hx with rfl | hx <;> rcases hx' with rfl | hx'
      · exact hab rfl
      · rw [ha, Option.some.injEq] at hx'; exact irr v (by rwa [← hx'] at hb)
      · rw [hb, Option.some.injEq] at hx; exact irr v (by rwa [← hx] at ha)
      · exact hab (by rw [hx] at hx'; exact Option.some.inj hx')
  have imgW : W.image (offset v) ⊆ kingBall := by
    intro o ho
    obtain ⟨x, hxW, rfl⟩ := mem_image.1 ho
    obtain ⟨u, hu, hx⟩ := (memW x).1 hxW
    have hxv : x ≠ v := by
      intro e
      rcases hx with e' | hx
      · exact irr v (by rwa [← e', e] at hu)
      · rw [e, root] at hx; cases hx
    have a1 := king_offset (H.edge u v hu).symm v
    rw [off0] at a1
    refine mem_erase.2 ⟨fun e => hxv (offset_injective v (by rw [e, off0])), mem_product.2 ?_⟩
    simp only [mem_Icc]
    simp only at a1
    rcases hx with rfl | hx
    · omega
    · have a2 := king_offset (H.edge x u hx).symm v
      omega
  have cardImg : #(W.image (offset v)) = #W := card_image_of_injective _ (offset_injective v)
  have ball24 : #kingBall = 24 := by decide
  have W24 : #W ≤ 24 := by rw [← cardImg, ← ball24]; exact card_le_card imgW
  have le1 : ∑ u ∈ children par v, (1 + clog (sz u)) ≤ ∑ u ∈ children par v, (1 + #(children par u)) :=
    sum_le_sum fun u _ => by have := clog_le (H.doubling u); omega
  obtain ⟨f1, f2, f3⟩ := cost_facts
  have hN : h v < 69 := by
    by_contra hc
    have := H.crown v
    rw [hsv, show min (h v) 69 = 69 by omega, f2] at this
    omega
  have hcr := H.crown v
  rw [hsv, show min (h v) 69 = h v by omega] at hcr
  have f4 := f1 (h v) hN (by omega)
  -- the 24 cells around v are all used
  have full : W.image (offset v) = kingBall :=
    eq_of_subset_of_card_le imgW (by rw [cardImg, ball24]; omega)
  have used : ∀ y, offset v y ∈ kingBall → y ∈ W := by
    intro y hy
    rw [← full] at hy
    obtain ⟨x, hx, e⟩ := mem_image.1 hy
    rwa [← offset_injective v e]
  -- a child B with at least 31 tokens
  obtain ⟨B, hB, big31⟩ : ∃ B ∈ children par v, 31 ≤ sz B := by
    by_contra hc
    push Not at hc
    have := H.small v fun u hu => by have := hc u hu; omega
    rw [hsv, show min (h v) 69 = h v by omega] at this
    omega
  have pB := mem.1 hB
  have cB : #(children par B) = clog (sz B) := by
    refine le_antisymm ?_ (clog_le (H.doubling B))
    by_contra hc
    have := sum_lt_sum (s := children par v) (f := fun u => 1 + clog (sz u))
      (g := fun u => 1 + #(children par u)) (fun u _ => by have := clog_le (H.doubling u); omega)
      ⟨B, hB, by omega⟩
    omega
  have hsB := H.half B v pB
  -- Y: the grandchildren of B
  let Y := (children par B).biUnion (children par)
  have cardY : #Y = ∑ x ∈ children par B, #(children par x) := card_biUnion (children_disjoint par)
  have ten : 10 ≤ #Y := by
    have c1 := H.crown B
    rw [show min (sz B) 69 = sz B by omega] at c1
    have c2 := f3 (sz B) (by omega) big31
    have c3 : ∑ x ∈ children par B, (1 + clog (sz x)) ≤ ∑ x ∈ children par B, (1 + #(children par x)) :=
      sum_le_sum fun u _ => by have := clog_le (H.doubling u); omega
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at c1 c3
    rw [cB] at c1 c3
    rw [← cardY] at c3
    omega
  have oB := king_offset (H.edge B v pB).symm v
  rw [off0] at oB
  simp only at oB
  have nine := nine_cells (offset v B) (by simp only [mem_product, mem_Icc]; omega)
  have imgY : #Y ≤ 9 := by
    refine (card_le_card_of_injOn (offset v) (fun y hy => ?_) (offset_injective v).injOn).trans nine
    obtain ⟨x, hx, hy⟩ := mem_biUnion.1 (mem_coe.1 hy)
    have hx := mem.1 hx
    have hy := mem.1 hy
    have o1 := king_offset (H.edge x B hx).symm v
    have o2 := king_offset (H.edge y x hy).symm v
    refine mem_filter.2 ⟨by simp only [mem_product, mem_Icc]; omega, by omega, fun inside => ?_⟩
    have hyv : y ≠ v := fun e => by rw [e, root] at hy; cases hy
    have hyW : y ∈ W := used y (mem_erase.2 ⟨fun e => hyv (offset_injective v (by rw [e, off0])),
      mem_product.2 (by simp only [mem_Icc]; omega)⟩)
    obtain ⟨u, hu, e⟩ := (memW y).1 hyW
    rcases e with rfl | e
    · rw [hu, Option.some.injEq] at hy
      rw [← hy, root] at hx
      simp at hx
    · rw [hy, Option.some.injEq] at e
      rw [← e, hx, Option.some.injEq] at hu
      rw [hu, root] at pB
      simp at pB
  omega

/-- at(K(m, n)) ≥ mn/66. -/
theorem king_lower_bound_66 (m n : ℕ) : m * n ≤ 66 * acquisition (KRect m n) := by
  have := volume_bound (G := KRect m n) (M := 66) fun _ hr v => king_stack_le_66 hr v
  rw [Nat.ceil_le, div_le_iff₀ (by norm_num)] at this
  simp only [Fintype.card_prod, Fintype.card_fin] at this
  have : m * n ≤ acquisition (KRect m n) * 66 := by exact_mod_cast this
  omega

/-! ## 5. Placing many copies of small stacks on a big board -/

/-- A stack given by its moves: the cells of `moves` and `root` are relative to `corner`. -/
structure Tile where
  corner : Cell
  root : Cell
  moves : List (Cell × Cell)

namespace Tile

/-- The cells of a tile inside its box: the root and every cell that is moved away. -/
def box (t : Tile) : List Cell := t.root :: t.moves.map Prod.fst

/-- The cells of a tile, `corner` included. -/
def cells (t : Tile) : List Cell := t.box.map fun p => (p.1 + t.corner.1, p.2 + t.corner.2)

end Tile

def cellMem (p : Cell) (l : List Cell) : Bool := l.any fun q => Nat.beq p.1 q.1 && Nat.beq p.2 q.2

theorem cellMem_iff {p : Cell} {l : List Cell} : cellMem p l = true ↔ p ∈ l := by
  simp only [cellMem, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq]
  constructor
  · rintro ⟨q, hq, h1, h2⟩
    rwa [show p = q from Prod.ext h1 h2]
  · exact fun h => ⟨p, h, rfl, rfl⟩

def boxSlot (p : Cell) : ℕ := p.1 * 16 + p.2

/-- Replays the moves of one tile alone, checking each one. -/
def replay (cs : List Cell) : List (Cell × Cell) → ℕ → Bool
  | [], _ => true
  | (a, b) :: rest, S =>
    cellMem a cs && cellMem b cs && !(Nat.beq a.1 b.1 && Nat.beq a.2 b.2) && decide (kingStep a b) &&
    Nat.ble 1 (digit S (boxSlot a)) && Nat.ble (digit S (boxSlot a)) (digit S (boxSlot b)) &&
    Nat.ble (digit S (boxSlot b) + digit S (boxSlot a)) 255 &&
    replay cs rest (S - digit S (boxSlot a) * 256 ^ boxSlot a + digit S (boxSlot a) * 256 ^ boxSlot b)

/-- A tile is good if its 65 moves are legal and it lies in a 16 × 16 box. -/
def Tile.good (t : Tile) : Bool :=
  replay t.box t.moves (ones 256) && Nat.beq t.moves.length 65 &&
  t.box.all fun p => Nat.blt p.1 16 && Nat.blt p.2 16

section Placing
variable {a b : ℕ}

/-- Moves of a tile can be played on the board at any place `d` where its cells lie on the
board, and they touch nothing else. -/
theorem replay_sound (cs : List Cell) (d : Cell)
    (hin : ∀ p ∈ cs, p.1 + d.1 < a ∧ p.2 + d.2 < b ∧ p.2 < 16) :
    ∀ (moves : List (Cell × Cell)) (S : ℕ) (h : Fin a × Fin b → ℕ),
    Reachable (KRect a b) h →
    (∀ v : Fin a × Fin b, ∀ p ∈ cs, v.1.val = p.1 + d.1 → v.2.val = p.2 + d.2 →
      digit S (boxSlot p) = h v) →
    replay cs moves S = true →
    ∃ h', Reachable (KRect a b) h' ∧ numStacks h' + moves.length = numStacks h ∧
      ∀ v : Fin a × Fin b, (∀ p ∈ cs, ¬ (v.1.val = p.1 + d.1 ∧ v.2.val = p.2 + d.2)) → h' v = h v
  | [], _, h, hr, _, _ => ⟨h, hr, rfl, fun _ _ => rfl⟩
  | (x, y) :: rest, S, h, hr, hS, ok => by
    simp only [replay, Bool.and_eq_true, Nat.ble_eq, cellMem_iff, decide_eq_true_eq,
      Bool.not_eq_true', Bool.and_eq_false_iff] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨hx, hy⟩, hne⟩, hk⟩, h1⟩, h2⟩, h3⟩, ok⟩ := ok
    obtain ⟨x1, x2, x3⟩ := hin x hx
    obtain ⟨y1, y2, y3⟩ := hin y hy
    have hxy : x.1 ≠ y.1 ∨ x.2 ≠ y.2 := by
      rcases hne with h | h
      · exact .inl fun e => by simp [e] at h
      · exact .inr fun e => by simp [e] at h
    let u : Fin a × Fin b := (⟨x.1 + d.1, x1⟩, ⟨x.2 + d.2, x2⟩)
    let v : Fin a × Fin b := (⟨y.1 + d.1, y1⟩, ⟨y.2 + d.2, y2⟩)
    have hu : digit S (boxSlot x) = h u := hS u x hx rfl rfl
    have hv : digit S (boxSlot y) = h v := hS v y hy rfl rfl
    have huv : u ≠ v := by
      intro e
      have e1 : x.1 + d.1 = y.1 + d.1 := congrArg (fun w => w.1.val) e
      have e2 : x.2 + d.2 = y.2 + d.2 := congrArg (fun w => w.2.val) e
      omega
    have adj : (KRect a b).Adj u v := by
      refine ⟨huv, .inl ?_⟩
      unfold kingStep at hk ⊢
      simp only [rectName, u, v]
      omega
    have m : Move (KRect a b) h (shift h u v) := ⟨u, v, adj, by omega, by omega, rfl⟩
    have hs : boxSlot y ≠ boxSlot x := by unfold boxSlot; omega
    obtain ⟨h', hr', hc, hf⟩ := replay_sound cs d hin rest _ (shift h u v) (hr.tail m) (by
      intro w p hp e1 e2
      have p3 := (hin p hp).2.2
      rw [digit_add (by rw [digit_clear, ite_eq_right hs]; omega), digit_clear, digit_clear,
        ite_eq_right hs, shift_apply]
      by_cases hwu : w = u
      · have f1 : p.1 + d.1 = x.1 + d.1 := by rw [← e1, hwu]
        have f2 : p.2 + d.2 = x.2 + d.2 := by rw [← e2, hwu]
        have : p = x := Prod.ext (by omega) (by omega)
        subst this
        simp [hwu, hs.symm]
      · have n1 : boxSlot p ≠ boxSlot x := fun e => hwu (Prod.ext
          (Fin.ext (by simp only [u]; unfold boxSlot at e; omega))
          (Fin.ext (by simp only [u]; unfold boxSlot at e; omega)))
        by_cases hwv : w = v
        · have f1 : p.1 + d.1 = y.1 + d.1 := by rw [← e1, hwv]
          have f2 : p.2 + d.2 = y.2 + d.2 := by rw [← e2, hwv]
          have : p = y := Prod.ext (by omega) (by omega)
          subst this
          rw [ite_eq_left rfl, ite_eq_right hwu, ite_eq_left hwv, hu, hv]
        · have n2 : boxSlot p ≠ boxSlot y := fun e => hwv (Prod.ext
            (Fin.ext (by simp only [v]; unfold boxSlot at e; omega))
            (Fin.ext (by simp only [v]; unfold boxSlot at e; omega)))
          rw [ite_eq_right n2, ite_eq_right n1, ite_eq_right hwu, ite_eq_right hwv]
          exact hS w p hp e1 e2) ok
    refine ⟨h', hr', by have := numStacks_move m; simp only [List.length_cons]; omega, ?_⟩
    intro w hw
    rw [hf w hw, shift_apply, ite_eq_right, ite_eq_right]
    · rintro rfl; exact hw y hy ⟨rfl, rfl⟩
    · rintro rfl; exact hw x hx ⟨rfl, rfl⟩

/-- `v` is covered by the copy of `t` moved by `d`. -/
def Covers (t : Tile) (d : Cell) (v : Fin a × Fin b) : Prop :=
  ∃ p ∈ t.cells, v.1.val = p.1 + d.1 ∧ v.2.val = p.2 + d.2

theorem play_tile {t : Tile} (ok : t.good = true) (d : Cell)
    (hin : ∀ p ∈ t.cells, p.1 + d.1 < a ∧ p.2 + d.2 < b)
    {h : Fin a × Fin b → ℕ} (hr : Reachable (KRect a b) h) (h1 : ∀ v, Covers t d v → h v = 1) :
    ∃ h', Reachable (KRect a b) h' ∧ numStacks h' + 65 = numStacks h ∧
      ∀ v, ¬ Covers t d v → h' v = h v := by
  simp only [Tile.good, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, Nat.blt_eq] at ok
  obtain ⟨⟨ok, len⟩, small⟩ := ok
  have cov : ∀ v : Fin a × Fin b, ∀ p ∈ t.box, v.1.val = p.1 + (t.corner.1 + d.1) →
      v.2.val = p.2 + (t.corner.2 + d.2) → Covers t d v := fun v p hp e1 e2 =>
    ⟨_, List.mem_map.2 ⟨p, hp, rfl⟩, by simp only; omega, by simp only; omega⟩
  obtain ⟨h', hr', hc, hf⟩ := replay_sound (a := a) (b := b) t.box
    (t.corner.1 + d.1, t.corner.2 + d.2) (fun p hp => by
      have := hin _ (List.mem_map.2 ⟨p, hp, rfl⟩)
      have := small p hp
      simp only at *
      omega) t.moves (ones 256) h hr (fun v p hp e1 e2 => by
      rw [h1 v (cov v p hp e1 e2)]
      have := small p hp
      exact digit_ones _ _ (by unfold boxSlot; omega)) ok
  refine ⟨h', hr', by omega, fun v hv => hf v fun p hp e => hv (cov v p hp e.1 e.2)⟩

/-- **Packing.** `n` disjoint copies of good tiles on the a × b king board save 65 n stacks. -/
theorem packing {ι : Type*} [DecidableEq ι] (F : Finset ι) (t : ι → Tile) (d : ι → Cell)
    (ok : ∀ i ∈ F, (t i).good = true)
    (hin : ∀ i ∈ F, ∀ p ∈ (t i).cells, p.1 + (d i).1 < a ∧ p.2 + (d i).2 < b)
    (disj : ∀ i ∈ F, ∀ j ∈ F, ∀ v : Fin a × Fin b, Covers (t i) (d i) v → Covers (t j) (d j) v → i = j) :
    acquisition (KRect a b) + 65 * #F ≤ a * b := by
  suffices ∃ h, Reachable (KRect a b) h ∧ numStacks h + 65 * #F = a * b ∧
      ∀ v, (∀ i ∈ F, ¬ Covers (t i) (d i) v) → h v = 1 by
    obtain ⟨h, hr, hc, _⟩ := this
    have := acquisition_le hr
    omega
  induction F using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, .refl, by simp [numStacks], fun _ _ => rfl⟩
  | insert i F hi ih =>
    obtain ⟨h, hr, hc, h1⟩ := ih (fun j hj => ok j (mem_insert_of_mem hj))
      (fun j hj => hin j (mem_insert_of_mem hj))
      (fun j hj k hk => disj j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
    obtain ⟨h', hr', hc', hf⟩ := play_tile (ok i (mem_insert_self _ _)) (d i)
      (hin i (mem_insert_self _ _)) hr (fun v hv => h1 v fun j hj hv' => hi (by
        rw [disj i (mem_insert_self _ _) j (mem_insert_of_mem hj) v hv hv']; exact hj))
    refine ⟨h', hr', by rw [card_insert_of_notMem hi]; omega, fun v hv => ?_⟩
    rw [hf v (hv i (mem_insert_self _ _))]
    exact h1 v fun j hj => hv j (mem_insert_of_mem hj)

end Placing

/-! ## 6. The twenty stacks (data)

Each stack is a list of moves (from, to) inside a small box, with the place of the box on the board. -/

def tileM0 : Tile := ⟨(0,49), (3,5), [
  ((0,1),(1,2)), ((0,2),(1,3)), ((1,2),(1,3)), ((0,3),(1,4)), ((2,3),(2,4)), ((1,4),(2,4)),
  ((1,3),(2,4)), ((1,6),(2,5)), ((0,4),(1,5)), ((0,5),(1,5)), ((0,6),(1,7)), ((0,7),(1,8)),
  ((0,8),(1,8)), ((1,9),(1,8)), ((2,9),(2,8)), ((3,8),(2,7)), ((2,8),(2,7)), ((1,8),(2,7)),
  ((4,8),(3,7)), ((3,6),(2,6)), ((1,7),(2,6)), ((3,7),(2,6)), ((1,5),(2,6)), ((2,7),(2,6)),
  ((6,7),(5,7)), ((4,7),(4,6)), ((5,7),(4,6)), ((7,6),(6,6)), ((5,6),(5,5)), ((6,6),(5,5)),
  ((6,5),(5,4)), ((7,5),(7,4)), ((7,3),(6,3)), ((7,4),(6,3)), ((7,1),(7,2)), ((4,0),(5,0)),
  ((6,0),(5,1)), ((5,0),(5,1)), ((6,1),(6,2)), ((7,2),(6,2)), ((5,1),(6,2)), ((4,1),(5,2)),
  ((6,4),(5,3)), ((5,2),(5,3)), ((6,3),(5,3)), ((6,2),(5,3)), ((0,0),(1,1)), ((2,1),(2,2)),
  ((1,1),(2,2)), ((3,1),(3,2)), ((4,2),(3,3)), ((3,2),(3,3)), ((2,2),(3,3)), ((4,3),(4,4)),
  ((5,4),(4,4)), ((5,5),(4,4)), ((3,3),(4,4)), ((5,3),(4,4)), ((3,4),(3,5)), ((4,5),(3,5)),
  ((2,5),(3,5)), ((4,6),(3,5)), ((2,4),(3,5)), ((2,6),(3,5)), ((4,4),(3,5))]⟩

def tileM1 : Tile := ⟨(0,40), (4,4), [
  ((7,8),(6,7)), ((7,7),(6,6)), ((6,7),(6,6)), ((7,6),(6,5)), ((5,6),(5,5)), ((6,5),(5,5)),
  ((6,6),(5,5)), ((6,3),(5,4)), ((7,4),(6,4)), ((7,5),(6,4)), ((7,3),(6,2)), ((6,0),(6,1)),
  ((7,1),(6,1)), ((7,2),(6,1)), ((5,0),(5,1)), ((4,1),(5,2)), ((5,1),(5,2)), ((6,1),(5,2)),
  ((3,1),(4,2)), ((4,3),(5,3)), ((4,2),(5,3)), ((6,2),(5,3)), ((6,4),(5,3)), ((5,2),(5,3)),
  ((1,2),(2,2)), ((3,2),(3,3)), ((2,2),(3,3)), ((0,3),(1,3)), ((2,3),(2,4)), ((1,3),(2,4)),
  ((1,4),(2,5)), ((0,4),(0,5)), ((0,6),(1,6)), ((0,5),(1,6)), ((0,8),(0,7)), ((3,9),(2,9)),
  ((1,9),(2,8)), ((2,9),(2,8)), ((1,8),(1,7)), ((0,7),(1,7)), ((2,8),(1,7)), ((3,8),(2,7)),
  ((1,5),(2,6)), ((2,7),(2,6)), ((1,6),(2,6)), ((1,7),(2,6)), ((7,9),(6,8)), ((5,8),(5,7)),
  ((6,8),(5,7)), ((4,8),(4,7)), ((3,7),(4,6)), ((4,7),(4,6)), ((5,7),(4,6)), ((3,6),(3,5)),
  ((2,5),(3,5)), ((2,4),(3,5)), ((4,6),(3,5)), ((2,6),(3,5)), ((3,4),(4,4)), ((4,5),(4,4)),
  ((5,4),(4,4)), ((3,3),(4,4)), ((5,5),(4,4)), ((5,3),(4,4)), ((3,5),(4,4))]⟩

def tileM2 : Tile := ⟨(0,56), (3,6), [
  ((0,2),(0,3)), ((1,3),(1,4)), ((0,3),(1,4)), ((0,4),(1,5)), ((2,4),(2,5)), ((1,5),(2,5)),
  ((1,4),(2,5)), ((1,7),(2,6)), ((0,6),(0,7)), ((0,5),(1,6)), ((0,7),(1,6)), ((0,9),(0,8)),
  ((0,10),(1,10)), ((2,10),(1,9)), ((1,10),(1,9)), ((2,9),(1,8)), ((0,8),(1,8)), ((1,9),(1,8)),
  ((4,9),(3,8)), ((2,8),(2,7)), ((3,8),(2,7)), ((1,6),(2,7)), ((1,8),(2,7)), ((3,9),(4,8)),
  ((5,7),(4,7)), ((5,8),(4,7)), ((4,8),(4,7)), ((7,8),(7,7)), ((6,8),(6,7)), ((7,7),(6,7)),
  ((7,6),(6,5)), ((6,6),(5,6)), ((6,5),(5,6)), ((6,7),(5,6)), ((7,3),(6,4)), ((7,4),(6,4)),
  ((7,5),(6,4)), ((7,2),(6,3)), ((7,0),(7,1)), ((6,1),(6,2)), ((7,1),(6,2)), ((5,1),(4,2)),
  ((5,2),(5,3)), ((4,2),(5,3)), ((6,2),(5,3)), ((4,3),(5,4)), ((6,3),(5,4)), ((6,4),(5,4)),
  ((5,3),(5,4)), ((3,2),(3,3)), ((3,5),(4,4)), ((3,3),(4,4)), ((2,3),(3,4)), ((5,5),(4,5)),
  ((3,4),(4,5)), ((4,4),(4,5)), ((5,6),(4,5)), ((5,4),(4,5)), ((3,7),(3,6)), ((4,6),(3,6)),
  ((2,6),(3,6)), ((4,7),(3,6)), ((2,5),(3,6)), ((2,7),(3,6)), ((4,5),(3,6))]⟩

def tileM3 : Tile := ⟨(0,32), (4,4), [
  ((7,8),(7,7)), ((6,7),(6,6)), ((7,7),(6,6)), ((7,6),(6,5)), ((5,6),(5,5)), ((6,5),(5,5)),
  ((6,6),(5,5)), ((6,3),(5,4)), ((7,4),(7,3)), ((7,5),(6,4)), ((7,3),(6,4)), ((7,1),(7,2)),
  ((7,0),(6,0)), ((5,0),(6,1)), ((6,0),(6,1)), ((5,1),(6,2)), ((7,2),(6,2)), ((6,1),(6,2)),
  ((3,1),(4,2)), ((5,2),(5,3)), ((4,2),(5,3)), ((6,4),(5,3)), ((6,2),(5,3)), ((4,1),(3,2)),
  ((2,2),(3,3)), ((2,3),(3,3)), ((3,2),(3,3)), ((0,2),(0,3)), ((1,2),(1,3)), ((0,3),(1,3)),
  ((0,4),(1,5)), ((1,4),(2,4)), ((1,5),(2,4)), ((1,3),(2,4)), ((0,5),(1,6)), ((0,6),(1,6)),
  ((0,7),(1,6)), ((0,8),(1,7)), ((0,10),(0,9)), ((1,9),(1,8)), ((0,9),(1,8)), ((2,9),(3,8)),
  ((2,8),(2,7)), ((3,8),(2,7)), ((1,8),(2,7)), ((3,7),(2,6)), ((1,7),(2,6)), ((1,6),(2,6)),
  ((2,7),(2,6)), ((4,8),(4,7)), ((4,5),(3,6)), ((4,7),(3,6)), ((5,7),(4,6)), ((2,5),(3,5)),
  ((4,6),(3,5)), ((3,6),(3,5)), ((2,4),(3,5)), ((2,6),(3,5)), ((3,4),(4,4)), ((4,3),(4,4)),
  ((5,4),(4,4)), ((3,3),(4,4)), ((5,5),(4,4)), ((5,3),(4,4)), ((3,5),(4,4))]⟩

def tilesM : Fin 4 → Tile := ![tileM0, tileM1, tileM2, tileM3]

def tileL0 : Tile := ⟨(4,0), (4,3), [
  ((5,1),(4,2)), ((5,0),(6,1)), ((6,0),(6,1)), ((7,0),(6,1)), ((7,1),(6,2)), ((4,1),(5,2)),
  ((6,2),(5,2)), ((6,1),(5,2)), ((2,6),(3,5)), ((2,8),(2,7)), ((3,7),(3,6)), ((2,7),(3,6)),
  ((4,6),(4,5)), ((3,5),(4,5)), ((3,6),(4,5)), ((8,3),(7,3)), ((7,2),(6,3)), ((7,3),(6,3)),
  ((7,4),(6,4)), ((5,8),(4,7)), ((5,7),(5,6)), ((4,7),(5,6)), ((7,7),(6,6)), ((6,8),(6,7)),
  ((8,4),(8,5)), ((8,6),(8,5)), ((9,6),(8,5)), ((8,7),(7,6)), ((6,7),(7,6)), ((8,5),(7,6)),
  ((7,5),(6,5)), ((6,6),(6,5)), ((5,6),(6,5)), ((7,6),(6,5)), ((5,3),(5,4)), ((5,5),(5,4)),
  ((6,4),(5,4)), ((6,3),(5,4)), ((4,5),(5,4)), ((6,5),(5,4)), ((0,1),(0,0)), ((1,1),(1,0)),
  ((0,0),(1,0)), ((2,0),(3,0)), ((1,2),(2,1)), ((3,0),(2,1)), ((1,0),(2,1)), ((0,2),(1,3)),
  ((1,4),(2,3)), ((1,3),(2,3)), ((4,0),(3,1)), ((2,2),(3,2)), ((3,1),(3,2)), ((2,3),(3,2)),
  ((2,1),(3,2)), ((1,5),(2,4)), ((2,5),(3,4)), ((2,4),(3,4)), ((3,3),(4,3)), ((4,4),(4,3)),
  ((4,2),(4,3)), ((3,4),(4,3)), ((5,2),(4,3)), ((3,2),(4,3)), ((5,4),(4,3))]⟩

def tileL1 : Tile := ⟨(6,24), (4,4), [
  ((1,1),(2,2)), ((0,1),(1,2)), ((1,3),(2,3)), ((1,2),(2,3)), ((3,0),(2,1)), ((5,0),(4,0)),
  ((5,1),(4,1)), ((4,0),(4,1)), ((3,1),(3,2)), ((2,1),(3,2)), ((4,1),(3,2)), ((4,2),(3,3)),
  ((2,2),(3,3)), ((2,3),(3,3)), ((3,2),(3,3)), ((1,4),(2,4)), ((0,7),(1,6)), ((1,5),(2,6)),
  ((1,6),(2,6)), ((2,5),(3,5)), ((2,4),(3,5)), ((2,6),(3,5)), ((5,2),(4,3)), ((7,2),(6,2)),
  ((6,3),(5,3)), ((6,2),(5,3)), ((0,6),(1,7)), ((3,9),(2,8)), ((1,7),(2,8)), ((2,9),(3,8)),
  ((2,7),(3,7)), ((3,8),(3,7)), ((2,8),(3,7)), ((4,8),(4,7)), ((4,9),(5,8)), ((6,8),(5,7)),
  ((5,8),(5,7)), ((3,6),(4,6)), ((4,7),(4,6)), ((5,7),(4,6)), ((3,7),(4,6)), ((6,7),(5,6)),
  ((7,1),(8,2)), ((8,3),(7,3)), ((8,2),(7,3)), ((8,4),(7,4)), ((7,5),(6,4)), ((7,4),(6,4)),
  ((7,3),(6,4)), ((8,5),(7,6)), ((7,7),(6,6)), ((7,6),(6,6)), ((5,4),(5,5)), ((6,5),(5,5)),
  ((5,6),(5,5)), ((6,6),(5,5)), ((6,4),(5,5)), ((4,6),(5,5)), ((3,4),(4,4)), ((4,5),(4,4)),
  ((4,3),(4,4)), ((5,3),(4,4)), ((3,5),(4,4)), ((3,3),(4,4)), ((5,5),(4,4))]⟩

def tileL2 : Tile := ⟨(8,7), (5,4), [
  ((3,1),(3,2)), ((4,2),(4,3)), ((3,2),(4,3)), ((1,2),(2,3)), ((3,3),(3,4)), ((2,3),(3,4)),
  ((2,4),(3,5)), ((1,5),(2,6)), ((0,6),(1,7)), ((0,8),(0,9)), ((1,9),(1,8)), ((0,9),(1,8)),
  ((1,6),(2,7)), ((1,7),(2,7)), ((1,8),(2,7)), ((5,9),(4,8)), ((2,8),(3,7)), ((4,8),(3,7)),
  ((2,5),(3,6)), ((2,6),(3,6)), ((3,7),(3,6)), ((2,7),(3,6)), ((3,8),(4,7)), ((4,9),(5,8)),
  ((6,8),(5,7)), ((5,8),(5,7)), ((6,7),(5,6)), ((4,7),(5,6)), ((5,7),(5,6)), ((4,6),(4,5)),
  ((3,5),(4,5)), ((3,4),(4,5)), ((5,6),(4,5)), ((3,6),(4,5)), ((6,6),(5,5)), ((5,0),(5,1)),
  ((4,1),(5,2)), ((5,1),(5,2)), ((10,2),(9,3)), ((8,1),(8,2)), ((9,3),(8,2)), ((9,4),(8,3)),
  ((7,1),(7,2)), ((8,3),(7,2)), ((8,2),(7,2)), ((8,4),(7,4)), ((6,2),(6,3)), ((7,3),(6,3)),
  ((7,4),(6,3)), ((5,2),(6,3)), ((7,2),(6,3)), ((8,5),(7,5)), ((7,8),(8,7)), ((7,7),(7,6)),
  ((8,7),(7,6)), ((6,4),(6,5)), ((7,5),(6,5)), ((7,6),(6,5)), ((4,4),(5,4)), ((5,3),(5,4)),
  ((5,5),(5,4)), ((4,3),(5,4)), ((6,5),(5,4)), ((6,3),(5,4)), ((4,5),(5,4))]⟩

def tileL3 : Tile := ⟨(11,16), (4,5), [
  ((5,2),(5,3)), ((4,0),(5,1)), ((6,1),(6,2)), ((5,1),(6,2)), ((7,0),(8,0)), ((8,2),(7,1)),
  ((8,0),(7,1)), ((9,1),(8,1)), ((8,3),(7,2)), ((8,1),(7,2)), ((7,1),(7,2)), ((8,4),(7,3)),
  ((7,4),(6,3)), ((7,3),(6,3)), ((6,2),(6,3)), ((7,2),(6,3)), ((8,6),(7,5)), ((7,6),(6,5)),
  ((7,5),(6,5)), ((2,2),(3,3)), ((3,0),(4,1)), ((3,1),(4,2)), ((4,1),(4,2)), ((3,2),(4,3)),
  ((3,3),(4,3)), ((4,2),(4,3)), ((6,4),(5,4)), ((5,3),(5,4)), ((6,5),(5,4)), ((4,3),(5,4)),
  ((6,3),(5,4)), ((4,4),(5,5)), ((7,7),(6,7)), ((5,7),(5,6)), ((6,6),(5,6)), ((6,7),(5,6)),
  ((2,1),(1,2)), ((1,4),(2,3)), ((1,2),(2,3)), ((1,3),(2,4)), ((2,5),(3,4)), ((2,4),(3,4)),
  ((2,3),(3,4)), ((0,5),(1,5)), ((0,7),(1,6)), ((1,5),(1,6)), ((1,9),(1,8)), ((1,7),(2,7)),
  ((1,8),(2,7)), ((1,6),(2,7)), ((4,8),(3,7)), ((2,8),(3,8)), ((5,8),(4,7)), ((3,8),(4,7)),
  ((2,6),(3,6)), ((3,7),(3,6)), ((4,7),(3,6)), ((2,7),(3,6)), ((3,5),(4,5)), ((4,6),(4,5)),
  ((5,5),(4,5)), ((5,6),(4,5)), ((3,4),(4,5)), ((3,6),(4,5)), ((5,4),(4,5))]⟩

def tilesL : Fin 4 → Tile := ![tileL0, tileL1, tileL2, tileL3]

def tileR0 : Tile := ⟨(10,57), (5,5), [
  ((4,7),(5,6)), ((4,8),(3,7)), ((3,8),(3,7)), ((2,8),(3,7)), ((2,7),(3,6)), ((5,7),(4,6)),
  ((3,6),(4,6)), ((3,7),(4,6)), ((7,2),(6,3)), ((7,0),(7,1)), ((6,1),(6,2)), ((7,1),(6,2)),
  ((5,2),(5,3)), ((6,3),(5,3)), ((6,2),(5,3)), ((1,5),(2,5)), ((2,6),(3,5)), ((2,5),(3,5)),
  ((2,4),(3,4)), ((4,0),(5,1)), ((4,1),(4,2)), ((5,1),(4,2)), ((2,1),(3,2)), ((3,0),(3,1)),
  ((1,4),(1,3)), ((1,2),(1,3)), ((0,2),(1,3)), ((1,1),(2,2)), ((3,1),(2,2)), ((1,3),(2,2)),
  ((2,3),(3,3)), ((3,2),(3,3)), ((4,2),(3,3)), ((2,2),(3,3)), ((4,5),(4,4)), ((4,3),(4,4)),
  ((3,4),(4,4)), ((3,5),(4,4)), ((5,3),(4,4)), ((3,3),(4,4)), ((9,7),(9,8)), ((8,7),(8,8)),
  ((9,8),(8,8)), ((7,8),(6,8)), ((8,6),(7,7)), ((6,8),(7,7)), ((8,8),(7,7)), ((9,6),(8,5)),
  ((8,4),(7,5)), ((8,5),(7,5)), ((5,8),(6,7)), ((7,6),(6,6)), ((6,7),(6,6)), ((7,5),(6,6)),
  ((7,7),(6,6)), ((8,3),(7,4)), ((7,3),(6,4)), ((7,4),(6,4)), ((6,5),(5,5)), ((5,4),(5,5)),
  ((5,6),(5,5)), ((6,4),(5,5)), ((4,6),(5,5)), ((6,6),(5,5)), ((4,4),(5,5))]⟩

def tileR1 : Tile := ⟨(9,32), (4,5), [
  ((7,8),(6,7)), ((8,8),(7,7)), ((7,6),(6,6)), ((7,7),(6,6)), ((5,9),(6,8)), ((3,9),(4,9)),
  ((3,8),(4,8)), ((4,9),(4,8)), ((5,8),(5,7)), ((6,8),(5,7)), ((4,8),(5,7)), ((4,7),(5,6)),
  ((6,7),(5,6)), ((6,6),(5,6)), ((5,7),(5,6)), ((7,5),(6,5)), ((8,2),(7,3)), ((7,4),(6,3)),
  ((7,3),(6,3)), ((6,4),(5,4)), ((6,5),(5,4)), ((6,3),(5,4)), ((3,7),(4,6)), ((1,7),(2,7)),
  ((2,6),(3,6)), ((2,7),(3,6)), ((8,3),(7,2)), ((5,0),(6,1)), ((7,2),(6,1)), ((6,0),(5,1)),
  ((6,2),(5,2)), ((5,1),(5,2)), ((6,1),(5,2)), ((4,1),(4,2)), ((4,0),(3,1)), ((2,1),(3,2)),
  ((3,1),(3,2)), ((5,3),(4,3)), ((4,2),(4,3)), ((3,2),(4,3)), ((5,2),(4,3)), ((2,2),(3,3)),
  ((1,8),(0,7)), ((0,6),(1,6)), ((0,7),(1,6)), ((0,5),(1,5)), ((1,4),(2,5)), ((1,5),(2,5)),
  ((1,6),(2,5)), ((0,4),(1,3)), ((1,2),(2,3)), ((1,3),(2,3)), ((3,5),(3,4)), ((2,4),(3,4)),
  ((3,3),(3,4)), ((2,3),(3,4)), ((2,5),(3,4)), ((4,3),(3,4)), ((5,5),(4,5)), ((4,4),(4,5)),
  ((4,6),(4,5)), ((3,6),(4,5)), ((5,4),(4,5)), ((5,6),(4,5)), ((3,4),(4,5))]⟩

def tileR2 : Tile := ⟨(5,49), (5,5), [
  ((7,8),(7,7)), ((6,7),(6,6)), ((7,7),(6,6)), ((9,7),(8,6)), ((7,6),(7,5)), ((8,6),(7,5)),
  ((8,5),(7,4)), ((9,4),(8,3)), ((10,3),(9,2)), ((10,1),(10,0)), ((9,0),(9,1)), ((10,0),(9,1)),
  ((9,3),(8,2)), ((9,2),(8,2)), ((9,1),(8,2)), ((5,0),(6,1)), ((8,1),(7,2)), ((6,1),(7,2)),
  ((8,4),(7,3)), ((8,3),(7,3)), ((7,2),(7,3)), ((8,2),(7,3)), ((7,1),(6,2)), ((6,0),(5,1)),
  ((4,1),(5,2)), ((5,1),(5,2)), ((4,2),(5,3)), ((6,2),(5,3)), ((5,2),(5,3)), ((6,3),(6,4)),
  ((7,4),(6,4)), ((7,5),(6,4)), ((5,3),(6,4)), ((7,3),(6,4)), ((4,3),(5,4)), ((5,9),(5,8)),
  ((6,8),(5,7)), ((5,8),(5,7)), ((0,7),(1,6)), ((2,8),(2,7)), ((1,6),(2,7)), ((1,5),(2,6)),
  ((3,8),(3,7)), ((2,6),(3,7)), ((2,7),(3,7)), ((2,5),(3,5)), ((4,7),(4,6)), ((3,6),(4,6)),
  ((3,5),(4,6)), ((5,7),(4,6)), ((3,7),(4,6)), ((2,4),(3,4)), ((3,1),(2,2)), ((3,2),(3,3)),
  ((2,2),(3,3)), ((4,5),(4,4)), ((3,4),(4,4)), ((3,3),(4,4)), ((6,5),(5,5)), ((5,6),(5,5)),
  ((5,4),(5,5)), ((6,6),(5,5)), ((4,4),(5,5)), ((4,6),(5,5)), ((6,4),(5,5))]⟩

def tileR3 : Tile := ⟨(3,40), (5,4), [
  ((4,7),(4,6)), ((5,9),(4,8)), ((3,8),(3,7)), ((4,8),(3,7)), ((2,9),(1,9)), ((1,7),(2,8)),
  ((1,9),(2,8)), ((0,8),(1,8)), ((1,6),(2,7)), ((1,8),(2,7)), ((2,8),(2,7)), ((1,5),(2,6)),
  ((2,5),(3,6)), ((2,6),(3,6)), ((3,7),(3,6)), ((2,7),(3,6)), ((1,3),(2,4)), ((2,3),(3,4)),
  ((2,4),(3,4)), ((7,7),(6,6)), ((6,9),(5,8)), ((6,8),(5,7)), ((5,8),(5,7)), ((6,7),(5,6)),
  ((6,6),(5,6)), ((5,7),(5,6)), ((3,5),(4,5)), ((4,6),(4,5)), ((3,4),(4,5)), ((5,6),(4,5)),
  ((3,6),(4,5)), ((5,5),(4,4)), ((2,2),(3,2)), ((4,2),(4,3)), ((3,3),(4,3)), ((3,2),(4,3)),
  ((7,8),(8,7)), ((8,5),(7,6)), ((8,7),(7,6)), ((8,6),(7,5)), ((7,4),(6,5)), ((7,5),(6,5)),
  ((7,6),(6,5)), ((9,4),(8,4)), ((9,2),(8,3)), ((8,4),(8,3)), ((8,0),(8,1)), ((8,2),(7,2)),
  ((8,1),(7,2)), ((8,3),(7,2)), ((5,1),(6,2)), ((7,1),(6,1)), ((4,1),(5,2)), ((6,1),(5,2)),
  ((7,3),(6,3)), ((6,2),(6,3)), ((5,2),(6,3)), ((7,2),(6,3)), ((6,4),(5,4)), ((5,3),(5,4)),
  ((4,4),(5,4)), ((4,3),(5,4)), ((6,5),(5,4)), ((6,3),(5,4)), ((4,5),(5,4))]⟩

def tilesR : Fin 4 → Tile := ![tileR0, tileR1, tileR2, tileR3]

def tileV0 : Tile := ⟨(16,0), (5,3), [
  ((1,0),(2,1)), ((2,0),(3,1)), ((2,1),(3,1)), ((3,0),(4,1)), ((3,2),(4,2)), ((4,1),(4,2)),
  ((3,1),(4,2)), ((6,1),(5,2)), ((4,0),(5,1)), ((5,0),(5,1)), ((6,0),(7,1)), ((7,0),(8,1)),
  ((8,0),(8,1)), ((9,1),(8,1)), ((9,2),(8,2)), ((8,3),(7,2)), ((8,2),(7,2)), ((8,1),(7,2)),
  ((8,4),(7,3)), ((6,3),(6,2)), ((7,1),(6,2)), ((7,3),(6,2)), ((5,1),(6,2)), ((7,2),(6,2)),
  ((7,6),(7,5)), ((7,4),(6,4)), ((7,5),(6,4)), ((6,7),(6,6)), ((6,5),(5,5)), ((6,6),(5,5)),
  ((5,6),(4,5)), ((5,7),(4,7)), ((3,7),(3,6)), ((4,7),(3,6)), ((1,7),(2,7)), ((0,4),(0,5)),
  ((0,6),(1,5)), ((0,5),(1,5)), ((1,6),(2,6)), ((2,7),(2,6)), ((1,5),(2,6)), ((1,4),(2,5)),
  ((4,6),(3,5)), ((2,5),(3,5)), ((3,6),(3,5)), ((2,6),(3,5)), ((0,0),(1,1)), ((1,2),(2,2)),
  ((1,1),(2,2)), ((1,3),(2,3)), ((2,4),(3,3)), ((2,3),(3,3)), ((2,2),(3,3)), ((3,4),(4,4)),
  ((4,5),(4,4)), ((5,5),(4,4)), ((3,3),(4,4)), ((3,5),(4,4)), ((4,3),(5,3)), ((5,4),(5,3)),
  ((5,2),(5,3)), ((6,4),(5,3)), ((4,2),(5,3)), ((6,2),(5,3)), ((4,4),(5,3))]⟩

def tileV1 : Tile := ⟨(7,0), (4,4), [
  ((8,7),(7,6)), ((7,7),(6,6)), ((7,6),(6,6)), ((6,7),(5,6)), ((6,5),(5,5)), ((5,6),(5,5)),
  ((6,6),(5,5)), ((3,6),(4,5)), ((4,7),(4,6)), ((5,7),(4,6)), ((3,7),(2,6)), ((0,6),(1,6)),
  ((1,7),(1,6)), ((2,7),(1,6)), ((0,5),(1,5)), ((1,4),(2,5)), ((1,5),(2,5)), ((1,6),(2,5)),
  ((1,3),(2,4)), ((3,4),(3,5)), ((2,4),(3,5)), ((2,6),(3,5)), ((4,6),(3,5)), ((2,5),(3,5)),
  ((2,1),(2,2)), ((2,3),(3,3)), ((2,2),(3,3)), ((3,0),(3,1)), ((3,2),(4,2)), ((3,1),(4,2)),
  ((4,1),(5,2)), ((4,0),(5,0)), ((6,0),(6,1)), ((5,0),(6,1)), ((8,0),(7,0)), ((9,3),(9,2)),
  ((9,1),(8,2)), ((9,2),(8,2)), ((8,1),(7,1)), ((7,0),(7,1)), ((8,2),(7,1)), ((8,3),(7,2)),
  ((5,1),(6,2)), ((7,2),(6,2)), ((6,1),(6,2)), ((7,1),(6,2)), ((9,7),(8,6)), ((8,5),(7,5)),
  ((8,6),(7,5)), ((8,4),(7,4)), ((7,3),(6,4)), ((7,4),(6,4)), ((7,5),(6,4)), ((6,3),(5,3)),
  ((5,2),(5,3)), ((4,2),(5,3)), ((6,4),(5,3)), ((6,2),(5,3)), ((4,3),(4,4)), ((5,4),(4,4)),
  ((4,5),(4,4)), ((3,3),(4,4)), ((5,5),(4,4)), ((3,5),(4,4)), ((5,3),(4,4))]⟩

def tileV2 : Tile := ⟨(23,0), (6,3), [
  ((2,0),(3,0)), ((3,1),(4,1)), ((3,0),(4,1)), ((4,0),(5,1)), ((4,2),(5,2)), ((5,1),(5,2)),
  ((4,1),(5,2)), ((7,1),(6,2)), ((6,0),(7,0)), ((5,0),(6,1)), ((7,0),(6,1)), ((9,0),(8,0)),
  ((10,0),(10,1)), ((10,2),(9,1)), ((10,1),(9,1)), ((9,2),(8,1)), ((8,0),(8,1)), ((9,1),(8,1)),
  ((9,4),(8,3)), ((8,2),(7,2)), ((8,3),(7,2)), ((6,1),(7,2)), ((8,1),(7,2)), ((9,3),(8,4)),
  ((7,5),(7,4)), ((8,5),(7,4)), ((8,4),(7,4)), ((8,7),(7,7)), ((8,6),(7,6)), ((7,7),(7,6)),
  ((6,7),(5,6)), ((6,6),(6,5)), ((5,6),(6,5)), ((7,6),(6,5)), ((3,7),(4,6)), ((4,7),(4,6)),
  ((5,7),(4,6)), ((2,7),(3,6)), ((0,7),(1,7)), ((1,6),(2,6)), ((1,7),(2,6)), ((1,5),(2,4)),
  ((2,5),(3,5)), ((2,4),(3,5)), ((2,6),(3,5)), ((3,4),(4,5)), ((3,6),(4,5)), ((4,6),(4,5)),
  ((3,5),(4,5)), ((2,3),(3,3)), ((5,3),(4,4)), ((3,3),(4,4)), ((3,2),(4,3)), ((5,5),(5,4)),
  ((4,3),(5,4)), ((4,4),(5,4)), ((6,5),(5,4)), ((4,5),(5,4)), ((7,3),(6,3)), ((6,4),(6,3)),
  ((6,2),(6,3)), ((7,4),(6,3)), ((5,2),(6,3)), ((7,2),(6,3)), ((5,4),(6,3))]⟩

def tileV3 : Tile := ⟨(32,0), (4,4), [
  ((8,7),(7,7)), ((7,6),(6,6)), ((7,7),(6,6)), ((6,7),(5,6)), ((6,5),(5,5)), ((5,6),(5,5)),
  ((6,6),(5,5)), ((3,6),(4,5)), ((4,7),(3,7)), ((5,7),(4,6)), ((3,7),(4,6)), ((1,7),(2,7)),
  ((0,7),(0,6)), ((0,5),(1,6)), ((0,6),(1,6)), ((1,5),(2,6)), ((2,7),(2,6)), ((1,6),(2,6)),
  ((1,3),(2,4)), ((2,5),(3,5)), ((2,4),(3,5)), ((4,6),(3,5)), ((2,6),(3,5)), ((1,4),(2,3)),
  ((2,2),(3,3)), ((3,2),(3,3)), ((2,3),(3,3)), ((2,0),(3,0)), ((2,1),(3,1)), ((3,0),(3,1)),
  ((4,0),(5,1)), ((4,1),(4,2)), ((5,1),(4,2)), ((3,1),(4,2)), ((5,0),(6,1)), ((6,0),(6,1)),
  ((7,0),(6,1)), ((8,0),(7,1)), ((10,0),(9,0)), ((9,1),(8,1)), ((9,0),(8,1)), ((9,2),(8,3)),
  ((8,2),(7,2)), ((8,3),(7,2)), ((8,1),(7,2)), ((7,3),(6,2)), ((7,1),(6,2)), ((6,1),(6,2)),
  ((7,2),(6,2)), ((8,4),(7,4)), ((5,4),(6,3)), ((7,4),(6,3)), ((7,5),(6,4)), ((5,2),(5,3)),
  ((6,4),(5,3)), ((6,3),(5,3)), ((4,2),(5,3)), ((6,2),(5,3)), ((4,3),(4,4)), ((3,4),(4,4)),
  ((4,5),(4,4)), ((3,3),(4,4)), ((5,5),(4,4)), ((3,5),(4,4)), ((5,3),(4,4))]⟩

def tilesV : Fin 4 → Tile := ![tileV0, tileV1, tileV2, tileV3]

def tileH0 : Tile := ⟨(0,7), (3,5), [
  ((0,3),(0,2)), ((0,0),(0,1)), ((1,1),(1,2)), ((0,1),(1,2)), ((2,2),(1,3)), ((0,2),(1,3)),
  ((1,2),(1,3)), ((0,5),(1,4)), ((0,7),(0,6)), ((0,4),(1,5)), ((0,6),(1,5)), ((2,3),(2,4)),
  ((1,4),(2,4)), ((1,5),(2,4)), ((1,3),(2,4)), ((1,6),(2,5)), ((1,8),(1,7)), ((2,7),(2,6)),
  ((1,7),(2,6)), ((4,2),(4,3)), ((6,3),(5,2)), ((6,2),(5,3)), ((5,2),(5,3)), ((3,3),(4,4)),
  ((5,4),(4,4)), ((4,3),(4,4)), ((5,3),(4,4)), ((2,9),(2,8)), ((3,8),(3,7)), ((2,8),(3,7)),
  ((7,3),(6,4)), ((8,4),(7,5)), ((7,4),(6,5)), ((7,5),(6,5)), ((4,5),(5,5)), ((6,4),(5,5)),
  ((6,5),(5,5)), ((6,7),(5,6)), ((3,10),(4,9)), ((3,9),(4,8)), ((4,9),(4,8)), ((7,6),(6,6)),
  ((8,8),(7,9)), ((7,10),(6,9)), ((7,7),(7,8)), ((6,9),(7,8)), ((5,9),(6,8)), ((7,9),(6,8)),
  ((7,8),(6,8)), ((5,8),(5,7)), ((6,6),(5,7)), ((4,8),(5,7)), ((6,8),(5,7)), ((4,7),(4,6)),
  ((5,6),(4,6)), ((3,7),(4,6)), ((5,5),(4,6)), ((5,7),(4,6)), ((3,4),(3,5)), ((3,6),(3,5)),
  ((2,5),(3,5)), ((2,6),(3,5)), ((4,4),(3,5)), ((2,4),(3,5)), ((4,6),(3,5))]⟩

def tileH1 : Tile := ⟨(24,6), (5,5), [
  ((8,7),(8,8)), ((8,10),(8,9)), ((7,9),(7,8)), ((8,9),(7,8)), ((6,8),(7,7)), ((8,8),(7,7)),
  ((7,8),(7,7)), ((8,5),(7,6)), ((8,3),(8,4)), ((8,6),(7,5)), ((8,4),(7,5)), ((6,7),(6,6)),
  ((7,6),(6,6)), ((7,5),(6,6)), ((7,7),(6,6)), ((7,4),(6,5)), ((7,2),(7,3)), ((6,3),(6,4)),
  ((7,3),(6,4)), ((4,8),(4,7)), ((2,7),(3,8)), ((2,8),(3,7)), ((3,8),(3,7)), ((3,6),(4,6)),
  ((5,7),(4,6)), ((4,7),(4,6)), ((3,7),(4,6)), ((6,1),(6,2)), ((5,2),(5,3)), ((6,2),(5,3)),
  ((1,7),(2,6)), ((0,6),(1,5)), ((1,6),(2,5)), ((1,5),(2,5)), ((4,5),(3,5)), ((2,6),(3,5)),
  ((2,5),(3,5)), ((2,3),(3,4)), ((5,0),(4,1)), ((5,1),(4,2)), ((4,1),(4,2)), ((1,4),(2,4)),
  ((0,2),(1,1)), ((1,0),(2,1)), ((1,3),(1,2)), ((2,1),(1,2)), ((3,1),(2,2)), ((1,1),(2,2)),
  ((1,2),(2,2)), ((3,2),(3,3)), ((2,4),(3,3)), ((4,2),(3,3)), ((2,2),(3,3)), ((4,3),(4,4)),
  ((3,4),(4,4)), ((5,3),(4,4)), ((3,5),(4,4)), ((3,3),(4,4)), ((5,4),(5,5)), ((5,6),(5,5)),
  ((6,5),(5,5)), ((6,4),(5,5)), ((4,6),(5,5)), ((6,6),(5,5)), ((4,4),(5,5))]⟩

def tileH2 : Tile := ⟨(8,6), (4,4), [
  ((2,2),(3,3)), ((2,3),(3,4)), ((0,2),(1,3)), ((1,4),(2,4)), ((1,3),(2,4)), ((1,6),(2,5)),
  ((0,3),(0,4)), ((0,6),(1,5)), ((0,4),(1,5)), ((1,10),(1,9)), ((0,7),(0,8)), ((1,9),(0,8)),
  ((2,9),(1,8)), ((2,8),(1,7)), ((1,8),(1,7)), ((0,8),(1,7)), ((3,8),(2,7)), ((3,7),(2,6)),
  ((2,7),(2,6)), ((1,5),(2,6)), ((1,7),(2,6)), ((4,8),(4,7)), ((7,7),(6,8)), ((6,7),(5,7)),
  ((6,8),(5,7)), ((5,6),(4,6)), ((4,7),(4,6)), ((5,7),(4,6)), ((3,6),(3,5)), ((2,5),(3,5)),
  ((2,4),(3,5)), ((4,6),(3,5)), ((2,6),(3,5)), ((3,1),(3,2)), ((5,0),(5,1)), ((4,1),(4,2)),
  ((5,1),(4,2)), ((5,2),(4,3)), ((3,2),(4,3)), ((4,2),(4,3)), ((7,0),(6,1)), ((7,1),(6,2)),
  ((6,1),(6,2)), ((7,2),(6,3)), ((8,2),(7,3)), ((8,4),(8,5)), ((8,3),(7,4)), ((8,5),(7,4)),
  ((7,5),(6,4)), ((7,3),(6,4)), ((7,4),(6,4)), ((5,4),(5,3)), ((6,3),(5,3)), ((6,2),(5,3)),
  ((6,4),(5,3)), ((7,6),(6,6)), ((6,5),(5,5)), ((6,6),(5,5)), ((4,5),(4,4)), ((3,3),(4,4)),
  ((3,4),(4,4)), ((5,5),(4,4)), ((4,3),(4,4)), ((5,3),(4,4)), ((3,5),(4,4))]⟩

def tileH3 : Tile := ⟨(16,7), (4,6), [
  ((6,8),(5,7)), ((6,7),(5,6)), ((8,8),(7,7)), ((7,6),(6,6)), ((7,7),(6,6)), ((7,4),(6,5)),
  ((8,7),(8,6)), ((8,4),(7,5)), ((8,6),(7,5)), ((7,0),(7,1)), ((8,3),(8,2)), ((7,1),(8,2)),
  ((6,1),(7,2)), ((6,2),(7,3)), ((7,2),(7,3)), ((8,2),(7,3)), ((5,2),(6,3)), ((5,3),(6,4)),
  ((6,3),(6,4)), ((7,5),(6,4)), ((7,3),(6,4)), ((4,2),(4,3)), ((1,3),(2,2)), ((2,3),(3,3)),
  ((2,2),(3,3)), ((3,4),(4,4)), ((4,3),(4,4)), ((3,3),(4,4)), ((5,4),(5,5)), ((6,5),(5,5)),
  ((6,6),(5,5)), ((4,4),(5,5)), ((6,4),(5,5)), ((5,9),(5,8)), ((3,10),(3,9)), ((4,9),(4,8)),
  ((3,9),(4,8)), ((3,8),(4,7)), ((5,8),(4,7)), ((4,8),(4,7)), ((1,10),(2,9)), ((1,9),(2,8)),
  ((2,9),(2,8)), ((1,8),(2,7)), ((0,8),(1,7)), ((0,6),(0,5)), ((0,7),(1,6)), ((0,5),(1,6)),
  ((1,5),(2,6)), ((1,7),(2,6)), ((1,6),(2,6)), ((3,6),(3,7)), ((2,7),(3,7)), ((2,8),(3,7)),
  ((2,6),(3,7)), ((1,4),(2,4)), ((2,5),(3,5)), ((2,4),(3,5)), ((4,5),(4,6)), ((5,6),(4,6)),
  ((5,7),(4,6)), ((3,5),(4,6)), ((4,7),(4,6)), ((3,7),(4,6)), ((5,5),(4,6))]⟩

def tilesH : Fin 4 → Tile := ![tileH0, tileH1, tileH2, tileH3]
/-! ## 7. The finite checks -/

/-- All cells of four tiles lie in rows r0..r1 and columns c0..c1, and the tiles are good. -/
def checkRange (T : Fin 4 → Tile) (r0 r1 c0 c1 : ℕ) : Bool :=
  (List.finRange 4).all fun s => (T s).good && (T s).cells.all fun x =>
    Nat.ble r0 x.1 && Nat.ble x.1 r1 && Nat.ble c0 x.2 && Nat.ble x.2 c1

theorem checkRange_iff {T : Fin 4 → Tile} {r0 r1 c0 c1 : ℕ} (h : checkRange T r0 r1 c0 c1 = true) (s : Fin 4) :
    (T s).good = true ∧ ∀ x ∈ (T s).cells, r0 ≤ x.1 ∧ x.1 ≤ r1 ∧ c0 ≤ x.2 ∧ x.2 ≤ c1 := by
  simp only [checkRange, List.all_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨g, h⟩ := h s (List.mem_finRange s)
  exact ⟨g, fun x hx => by have := h x hx; omega⟩

/-- Copies of four tiles moved by multiples of (p, q) never overlap. -/
def checkSelf (T : Fin 4 → Tile) (p q : ℕ) : Bool :=
  (List.finRange 4).all fun s => (List.finRange 4).all fun s' =>
    (T s).cells.all fun x => (T s').cells.all fun y =>
      !(Nat.beq (x.1 % p) (y.1 % p) && Nat.beq (x.2 % q) (y.2 % q)) ||
        (decide (s = s') && Nat.beq x.1 y.1 && Nat.beq x.2 y.2)

theorem checkSelf_iff {T : Fin 4 → Tile} {p q : ℕ} (h : checkSelf T p q = true) {s s' : Fin 4}
    {x y : Cell} (hx : x ∈ (T s).cells) (hy : y ∈ (T s').cells)
    (h1 : x.1 % p = y.1 % p) (h2 : x.2 % q = y.2 % q) : s = s' ∧ x.1 = y.1 ∧ x.2 = y.2 := by
  simp only [checkSelf, List.all_eq_true] at h
  have := h s (List.mem_finRange s) s' (List.mem_finRange s') x hx y hy
  simpa [h1, h2, and_assoc] using this

/-- The seam stacks `U` never meet the band stacks `T` on the wrong side: no cell of `T` and cell of
`U` in the same row mod 8 and column mod 33 have `T` at or left of `U` (`strict = false`),
or strictly right of it (`strict = true`). -/
def checkSeam (T U : Fin 4 → Tile) (strict : Bool) : Bool :=
  (List.finRange 4).all fun s => (List.finRange 4).all fun s' =>
    (T s).cells.all fun x => (U s').cells.all fun y =>
      !(Nat.beq (x.1 % 8) (y.1 % 8) && Nat.beq (x.2 % 33) (y.2 % 33) &&
        (if strict then Nat.blt y.2 x.2 else Nat.ble x.2 y.2))

theorem checkSeam_iff {T U : Fin 4 → Tile} {b : Bool} (h : checkSeam T U b = true) {s s' : Fin 4}
    {x y : Cell} (hx : x ∈ (T s).cells) (hy : y ∈ (U s').cells)
    (h1 : x.1 % 8 = y.1 % 8) (h2 : x.2 % 33 = y.2 % 33) :
    if b then x.2 ≤ y.2 else y.2 < x.2 := by
  simp only [checkSeam, List.all_eq_true] at h
  have := h s (List.mem_finRange s) s' (List.mem_finRange s') x hx y hy
  cases b <;> simp [h1, h2] at this ⊢ <;>
    rw [← Bool.not_eq_true] at this <;> simp only [Nat.ble_eq, Nat.blt_eq] at this <;> omega

theorem rangeM : checkRange tilesM 0 7 32 66 = true := by decide +kernel
theorem rangeL : checkRange tilesL 4 20 0 33 = true := by decide +kernel
theorem rangeR : checkRange tilesR 3 19 32 65 = true := by decide +kernel
theorem rangeV : checkRange tilesV 7 42 0 7 = true := by decide +kernel
theorem rangeH : checkRange tilesH 0 32 6 17 = true := by decide +kernel
theorem selfM : checkSelf tilesM 8 33 = true := by decide +kernel
theorem selfL : checkSelf tilesL 8 66 = true := by decide +kernel
theorem selfR : checkSelf tilesR 8 66 = true := by decide +kernel
theorem selfV : checkSelf tilesV 33 8 = true := by decide +kernel
theorem selfH : checkSelf tilesH 33 8 = true := by decide +kernel
theorem seamL : checkSeam tilesM tilesL false = true := by decide +kernel
theorem seamR : checkSeam tilesM tilesR true = true := by decide +kernel

/-! ## 8. The whole board

An a × b board with a = 8A + 33e and b = 33J + 8t is cut into a main block (8A rows, 33J columns),
t vertical strips of width 8 on its right and e horizontal strips of height 33 below. -/

/-- M: bands of height 8 in the middle. L, R: the two seams. V, H: the vertical and horizontal strips. -/
def family : Fin 5 → Fin 4 → Tile := ![tilesM, tilesL, tilesR, tilesV, tilesH]

/-- Where copy (i, j) of a family goes. -/
def place (A J : ℕ) (k : Fin 5) (i j : ℕ) : Cell :=
  ![(8 * i, 33 * j), (8 * i, 0), (8 * i, 33 * (J - 2)), (33 * i, 33 * J + 8 * j),
    (8 * A + 33 * i, 8 * j)] k

def copiesI (A e : ℕ) : Fin 5 → ℕ := ![A, A - 2, A - 2, 8 * A / 33 - 1, e]
def copiesJ (J t b : ℕ) : Fin 5 → ℕ := ![J - 2, 1, 1, t, b / 8 - 2]

theorem big_board (A J e t : ℕ) (hA : 4 ≤ A) (hJ : 3 ≤ J) :
    acquisition (KRect (8 * A + 33 * e) (33 * J + 8 * t)) +
      65 * (4 * (A * (J - 2)) + 8 * (A - 2) + 4 * ((8 * A / 33 - 1) * t) +
        4 * (e * ((33 * J + 8 * t) / 8 - 2))) ≤ (8 * A + 33 * e) * (33 * J + 8 * t) := by
  set b := 33 * J + 8 * t with hb
  let F : Finset ((_ : Fin 5) × (Fin 4 × ℕ × ℕ)) :=
    (univ : Finset (Fin 5)).sigma fun k => univ ×ˢ range (copiesI A e k) ×ˢ range (copiesJ J t b k)
  have cardF : #F = 4 * (A * (J - 2)) + 8 * (A - 2) + 4 * ((8 * A / 33 - 1) * t) +
      4 * (e * (b / 8 - 2)) := by
    simp only [F, card_sigma, card_product, card_range, card_univ, Fintype.card_fin,
      Fin.sum_univ_five]
    simp [copiesI, copiesJ]
    ring
  have mem : ∀ k s i j, (⟨k, s, i, j⟩ : (_ : Fin 5) × (Fin 4 × ℕ × ℕ)) ∈ F ↔
      i < copiesI A e k ∧ j < copiesJ J t b k := by
    intro k s i j; simp [F]
  have M := checkRange_iff rangeM
  have L := checkRange_iff rangeL
  have R := checkRange_iff rangeR
  have V := checkRange_iff rangeV
  have H := checkRange_iff rangeH
  rw [← cardF]
  refine packing F (fun x => family x.1 x.2.1) (fun x => place A J x.1 x.2.2.1 x.2.2.2) ?_ ?_ ?_
  · rintro ⟨k, s, i, j⟩ -
    fin_cases k
    exacts [(M s).1, (L s).1, (R s).1, (V s).1, (H s).1]
  · rintro ⟨k, s, i, j⟩ hi p hp
    rw [mem] at hi
    fin_cases k <;> simp [copiesI, copiesJ, family, place] at hi hp ⊢
    · have := (M s).2 p hp; omega
    · have := (L s).2 p hp; omega
    · have := (R s).2 p hp; omega
    · have := (V s).2 p hp; omega
    · have := (H s).2 p hp; omega
  · -- two copies of different families never meet
    have cross : ∀ k k' : Fin 5, k < k' → ∀ s s' i i' j j',
        i < copiesI A e k → j < copiesJ J t b k → i' < copiesI A e k' → j' < copiesJ J t b k' →
        ∀ v : Fin (8 * A + 33 * e) × Fin b, Covers (family k s) (place A J k i j) v →
        Covers (family k' s') (place A J k' i' j') v → False := by
      rintro k k' hk s s' i i' j j' h1 h2 h3 h4 v ⟨p, hp, e1, e2⟩ ⟨q, hq, e3, e4⟩
      fin_cases k <;> fin_cases k' <;> try (exfalso; revert hk; decide)
      all_goals simp [copiesI, copiesJ, family, place] at h1 h2 h3 h4 hp hq e1 e2 e3 e4
      · have := (M s).2 p hp; have := (L s').2 q hq
        have := checkSeam_iff seamL hp hq (by omega) (by omega)
        simp at this; omega
      · have := (M s).2 p hp; have := (R s').2 q hq
        have := checkSeam_iff seamR hp hq (by omega) (by omega)
        simp at this; omega
      · have := (M s).2 p hp; have := (V s').2 q hq; omega
      · have := (M s).2 p hp; have := (H s').2 q hq; omega
      · have := (L s).2 p hp; have := (R s').2 q hq; omega
      · have := (L s).2 p hp; have := (V s').2 q hq; omega
      · have := (L s).2 p hp; have := (H s').2 q hq; omega
      · have := (R s).2 p hp; have := (V s').2 q hq; omega
      · have := (R s).2 p hp; have := (H s').2 q hq; omega
      · have := (V s).2 p hp; have := (H s').2 q hq; omega
    rintro ⟨k, s, i, j⟩ hi ⟨k', s', i', j'⟩ hj v hv hv'
    rw [mem] at hi hj
    rcases lt_trichotomy k k' with hk | rfl | hk
    · exact (cross k k' hk s s' i i' j j' hi.1 hi.2 hj.1 hj.2 v hv hv').elim
    · obtain ⟨p, hp, e1, e2⟩ := hv
      obtain ⟨q, hq, e3, e4⟩ := hv'
      suffices s = s' ∧ i = i' ∧ j = j' by obtain ⟨rfl, rfl, rfl⟩ := this; rfl
      fin_cases k <;> simp [copiesI, copiesJ, family, place] at hi hj hp hq e1 e2 e3 e4
      · have := checkSelf_iff selfM hp hq (by omega) (by omega); refine ⟨this.1, ?_, ?_⟩ <;> omega
      · have := checkSelf_iff selfL hp hq (by omega) (by omega); refine ⟨this.1, ?_, ?_⟩ <;> omega
      · have := checkSelf_iff selfR hp hq (by omega) (by omega); refine ⟨this.1, ?_, ?_⟩ <;> omega
      · have := checkSelf_iff selfV hp hq (by omega) (by omega); refine ⟨this.1, ?_, ?_⟩ <;> omega
      · have := checkSelf_iff selfH hp hq (by omega) (by omega); refine ⟨this.1, ?_, ?_⟩ <;> omega
    · exact (cross k' k hk s' s i' i j' j hj.1 hj.2 hi.1 hi.2 v hv' hv).elim

/-- **The boundary costs a bounded number of stacks.** For a ≥ 263 and b ≥ 355,
at(K(a, b)) ≤ ab/66 + 22661. -/
theorem king_upper_bound (a b : ℕ) (ha : 263 ≤ a) (hb : 355 ≤ b) :
    66 * acquisition (KRect a b) ≤ a * b + 65 * 23009 := by
  obtain ⟨A, e, rfl, hA, he⟩ : ∃ A e, a = 8 * A + 33 * e ∧ 4 ≤ A ∧ e < 8 :=
    ⟨(a - 33 * (a % 8)) / 8, a % 8, by omega, by omega, by omega⟩
  obtain ⟨J, t, rfl, hJ, ht⟩ : ∃ J t, b = 33 * J + 8 * t ∧ 3 ≤ J ∧ t < 33 :=
    ⟨(b - 8 * (b * 29 % 33)) / 33, b * 29 % 33, by omega, by omega, by omega⟩
  have key := big_board A J e t hA hJ
  obtain ⟨J, rfl⟩ := Nat.exists_eq_add_of_le' hJ
  obtain ⟨A, rfl⟩ := Nat.exists_eq_add_of_le' hA
  obtain ⟨q, hq⟩ : ∃ q, 8 * (A + 4) / 33 - 1 = q := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, (33 * (J + 3) + 8 * t) / 8 - 2 = w := ⟨_, rfl⟩
  rw [hq, hw] at key
  have h1 : 8 * (A + 4) ≤ 33 * q + 65 := by omega
  have h2 : 33 * (J + 3) + 8 * t ≤ 8 * w + 23 := by omega
  have h3 := Nat.mul_le_mul_right (8 * t) h1
  have h4 := Nat.mul_le_mul_left (33 * e) h2
  have h5 : A + 4 - 2 = A + 2 := by omega
  have h6 : J + 3 - 2 = J + 1 := by omega
  rw [h5, h6] at key
  generalize acquisition (KRect (8 * (A + 4) + 33 * e) (33 * (J + 3) + 8 * t)) = n at key ⊢
  nlinarith

/-- **Question 4.24, second part.** For a ≥ 263 and b ≥ 355,
ab/66 ≤ at(K(a, b)) ≤ ab/66 + 22661. -/
theorem boundary_costs_boundedly_many_stacks (a b : ℕ) (h : 263 ≤ a ∧ 355 ≤ b) :
    (a * b : ℚ) / 66 ≤ acquisition (KRect a b) ∧
      (acquisition (KRect a b) : ℚ) ≤ a * b / 66 + 22661 := by
  have lo : ((a * b : ℕ) : ℚ) ≤ ((66 * acquisition (KRect a b) : ℕ) : ℚ) :=
    Nat.cast_le.2 (king_lower_bound_66 a b)
  have up : ((66 * acquisition (KRect a b) : ℕ) : ℚ) ≤ ((a * b + 65 * 23009 : ℕ) : ℚ) :=
    Nat.cast_le.2 (king_upper_bound a b h.1 h.2)
  push_cast at lo up
  constructor <;> linarith

/-- The same as "at(K(a, b)) = ab/66 + O(1) for large a, b". -/
theorem king_question_4_24 : ∃ C : ℚ, ∃ N : ℕ, ∀ a ≥ N, ∀ b ≥ N,
    |(acquisition (KRect a b) : ℚ) - a * b / 66| ≤ C :=
  ⟨22661, 355, fun a ha b hb => by
    have := boundary_costs_boundedly_many_stacks a b ⟨by omega, hb⟩
    rw [abs_le]
    constructor <;> linarith⟩

/-! ## 9. The half-plane -/

theorem fullM : ((List.range 8).all fun r => (List.range 33).all fun c => (List.finRange 4).any fun s =>
    (tilesM s).cells.any fun p => Nat.beq p.1 r && Nat.beq (p.2 % 33) c) = true := by decide +kernel

theorem lenM : ∀ s, (tilesM s).cells.length = 66 := by decide +kernel

/-- **The half-plane is tiled by stacks of 66.** Rows are 0, 1, 2, ... and columns are all integers.
Four stacks, each built from 66 cells by legal moves (`good`), are copied to all places
(8i, 33j) with i ≥ 0; every cell of the half-plane lies in exactly one copy. -/
theorem half_plane_tiled :
    (∀ s, (tilesM s).good = true ∧ (tilesM s).cells.length = 66) ∧
    ∀ (r : ℕ) (c : ℤ), ∃! x : Fin 4 × ℕ × ℤ,
      ∃ p ∈ (tilesM x.1).cells, r = p.1 + 8 * x.2.1 ∧ c = p.2 + 33 * x.2.2 := by
  have M := checkRange_iff rangeM
  refine ⟨fun s => ⟨(M s).1, lenM s⟩, fun r c => ?_⟩
  have full := fullM
  simp only [List.all_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true, Nat.beq_eq] at full
  obtain ⟨s, -, p, hp, h1, h2⟩ := full (r % 8) (by omega) (c % 33).toNat (by omega)
  refine ⟨(s, r / 8, (c - p.2) / 33), ⟨p, hp, by simp only; omega, by simp only; omega⟩, ?_⟩
  rintro ⟨s', i, j⟩ ⟨q, hq, e1, e2⟩
  simp only at hq e1 e2
  have := (M s).2 p hp
  have := (M s').2 q hq
  have key := checkSelf_iff selfM hp hq (by omega) (by omega)
  obtain ⟨rfl, k1, k2⟩ := key
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only <;> omega

end Stacking

#print axioms Stacking.king_upper_bound
#print axioms Stacking.half_plane_tiled
#print axioms Stacking.king_stack_le_66
#print axioms Stacking.boundary_costs_boundedly_many_stacks
#print axioms Stacking.king_question_4_24
