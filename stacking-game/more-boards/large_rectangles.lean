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

end Stacking

/-! ## 5. Cutting a board in two -/

namespace Stacking
open Finset Function

section Glue
variable {V V₁ V₂ : Type*} [DecidableEq V] [DecidableEq V₁] [DecidableEq V₂]
  {G : SimpleGraph V} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}

/-- Heights on the whole board from heights on its two parts. -/
def join (e : V₁ ⊕ V₂ ≃ V) (h₁ : V₁ → ℕ) (h₂ : V₂ → ℕ) : V → ℕ :=
  fun v => Sum.elim h₁ h₂ (e.symm v)

theorem join_left (e : V₁ ⊕ V₂ ≃ V) (h₁ : V₁ → ℕ) (h₂ : V₂ → ℕ) (a : V₁) :
    join e h₁ h₂ (e (.inl a)) = h₁ a := by simp [join]

theorem join_right (e : V₁ ⊕ V₂ ≃ V) (h₁ : V₁ → ℕ) (h₂ : V₂ → ℕ) (a : V₂) :
    join e h₁ h₂ (e (.inr a)) = h₂ a := by simp [join]

theorem move_left (e : V₁ ⊕ V₂ ≃ V) (he : ∀ a b, G₁.Adj a b → G.Adj (e (.inl a)) (e (.inl b)))
    {h h' : V₁ → ℕ} (k : V₂ → ℕ) (m : Move G₁ h h') : Move G (join e h k) (join e h' k) := by
  obtain ⟨u, v, huv, hu, hle, rfl⟩ := m
  refine ⟨e (.inl u), e (.inl v), he _ _ huv, by rwa [join_left], by rwa [join_left, join_left], ?_⟩
  funext w
  obtain ⟨w, rfl⟩ := e.surjective w
  rcases w with w | w
  · simp only [join_left, shift_apply, e.injective.eq_iff, Sum.inl.injEq]
  · simp [join_right, join_left, shift_apply]

theorem move_right (e : V₁ ⊕ V₂ ≃ V) (he : ∀ a b, G₂.Adj a b → G.Adj (e (.inr a)) (e (.inr b)))
    {h h' : V₂ → ℕ} (k : V₁ → ℕ) (m : Move G₂ h h') : Move G (join e k h) (join e k h') := by
  obtain ⟨u, v, huv, hu, hle, rfl⟩ := m
  refine ⟨e (.inr u), e (.inr v), he _ _ huv, by rwa [join_right], by rwa [join_right, join_right], ?_⟩
  funext w
  obtain ⟨w, rfl⟩ := e.surjective w
  rcases w with w | w
  · simp [join_right, join_left, shift_apply]
  · simp only [join_right, shift_apply, e.injective.eq_iff, Sum.inr.injEq]

variable [Fintype V] [Fintype V₁] [Fintype V₂]

/-- Cutting a board into two parts: the numbers of stacks add up. -/
theorem acquisition_cut (e : V₁ ⊕ V₂ ≃ V)
    (he₁ : ∀ a b, G₁.Adj a b → G.Adj (e (.inl a)) (e (.inl b)))
    (he₂ : ∀ a b, G₂.Adj a b → G.Adj (e (.inr a)) (e (.inr b))) :
    acquisition G ≤ acquisition G₁ + acquisition G₂ := by
  obtain ⟨h₁, r₁, s₁⟩ := acquisition_attained G₁
  obtain ⟨h₂, r₂, s₂⟩ := acquisition_attained G₂
  have start : join e (fun _ => 1) (fun _ => 1) = fun _ : V => 1 := by
    funext v
    unfold join
    rcases e.symm v with a | a <;> rfl
  have R₁ : ∀ {h}, Reachable G₁ h → Reachable G (join e h fun _ => 1) := by
    intro h r
    induction r with
    | refl => rw [start]; exact .refl
    | tail _ m ih => exact ih.tail (move_left e he₁ _ m)
  have R₂ : ∀ {h}, Reachable G₂ h → Reachable G (join e h₁ h) := by
    intro h r
    induction r with
    | refl => exact R₁ r₁
    | tail _ m ih => exact ih.tail (move_right e he₂ _ m)
  refine (acquisition_le (R₂ r₂)).trans (le_of_eq ?_)
  rw [← s₁, ← s₂]
  unfold numStacks
  rw [card_filter, card_filter, card_filter, ← e.sum_comp, Fintype.sum_sum_type]
  simp only [join_left, join_right]

end Glue

/-- at(K_{a,b}) -/
noncomputable abbrev A (a b : ℕ) : ℕ := acquisition (KRect a b)

theorem A_cols (a b c : ℕ) : A a (b + c) ≤ A a b + A a c := by
  refine acquisition_cut ((Equiv.prodSumDistrib _ _ _).symm.trans
    (Equiv.prodCongr (Equiv.refl _) finSumFinEquiv)) ?_ ?_
  · rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨h1, h2⟩
    refine ⟨fun h => h1 ?_, ?_⟩
    · simpa [Fin.ext_iff] using h
    · simpa [rectName, kingStep] using h2
  · rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨h1, h2⟩
    refine ⟨fun h => h1 ?_, ?_⟩
    · simpa [Fin.ext_iff] using h
    · simp only [rectName, kingStep] at h2 ⊢
      simp
      omega

theorem A_rows (a b c : ℕ) : A (a + b) c ≤ A a c + A b c := by
  refine acquisition_cut ((Equiv.sumProdDistrib _ _ _).symm.trans
    (Equiv.prodCongr finSumFinEquiv (Equiv.refl _))) ?_ ?_
  · rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨h1, h2⟩
    refine ⟨fun h => h1 ?_, ?_⟩
    · simpa [Fin.ext_iff] using h
    · simpa [rectName, kingStep] using h2
  · rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨h1, h2⟩
    refine ⟨fun h => h1 ?_, ?_⟩
    · simpa [Fin.ext_iff] using h
    · simp only [rectName, kingStep] at h2 ⊢
      simp
      omega

theorem A_zero_right (a : ℕ) : A a 0 = 0 :=
  Nat.le_zero.1 ((acquisition_le .refl).trans (by simp [numStacks]))

theorem A_zero_left (b : ℕ) : A 0 b = 0 :=
  Nat.le_zero.1 ((acquisition_le .refl).trans (by simp [numStacks]))

/-- A grid of i × j copies of one board. -/
theorem A_grid {p q k : ℕ} (h : A p q ≤ k) (i j : ℕ) : A (p * i) (q * j) ≤ k * (i * j) := by
  have row : ∀ j, A p (q * j) ≤ k * j := by
    intro j
    induction j with
    | zero => simp [A_zero_right]
    | succ j ih => rw [Nat.mul_succ, Nat.mul_succ]; exact (A_cols _ _ _).trans (by omega)
  induction i with
  | zero => simp [A_zero_left]
  | succ i ih =>
    rw [Nat.mul_succ]
    refine (A_rows _ _ _).trans ((Nat.add_le_add ih (row j)).trans (le_of_eq (by ring)))

/-! ## 6. The certificates -/

def moves_8_33 : List (Cell × Cell) := [
  ((2, 8), (3, 8)), ((1, 8), (2, 9)), ((3, 8), (2, 9)), ((4, 8), (3, 9)), ((1, 9), (2, 10)),
  ((1, 10), (2, 10)), ((3, 9), (2, 10)), ((2, 9), (2, 10)), ((0, 9), (0, 10)), ((0, 11), (1, 11)),
  ((0, 10), (1, 11)), ((0, 12), (1, 12)), ((1, 15), (0, 14)), ((3, 15), (2, 15)), ((0, 15), (1, 14)),
  ((2, 15), (1, 14)), ((0, 13), (1, 13)), ((0, 14), (1, 13)), ((1, 14), (1, 13)), ((2, 13), (2, 12)),
  ((1, 12), (2, 12)), ((1, 11), (2, 12)), ((1, 13), (2, 12)), ((2, 11), (3, 10)), ((5, 8), (5, 9)),
  ((4, 9), (4, 10)), ((5, 9), (4, 10)), ((2, 14), (3, 13)), ((4, 15), (5, 14)), ((3, 14), (4, 13)),
  ((5, 14), (4, 13)), ((6, 9), (5, 10)), ((6, 8), (7, 9)), ((7, 10), (6, 10)), ((7, 9), (6, 10)),
  ((6, 11), (5, 11)), ((5, 10), (5, 11)), ((6, 10), (5, 11)), ((7, 12), (7, 11)), ((7, 13), (6, 12)),
  ((7, 11), (6, 12)), ((7, 14), (6, 13)), ((4, 16), (5, 15)), ((7, 16), (6, 16)), ((5, 16), (6, 15)),
  ((6, 16), (6, 15)), ((7, 15), (6, 14)), ((5, 15), (6, 14)), ((6, 15), (6, 14)), ((4, 14), (5, 13)),
  ((6, 13), (5, 13)), ((6, 12), (5, 13)), ((6, 14), (5, 13)), ((5, 12), (4, 12)), ((3, 13), (4, 12)),
  ((4, 13), (4, 12)), ((5, 11), (4, 12)), ((5, 13), (4, 12)), ((3, 12), (3, 11)), ((4, 11), (3, 11)),
  ((3, 10), (3, 11)), ((4, 10), (3, 11)), ((2, 10), (3, 11)), ((2, 12), (3, 11)), ((4, 12), (3, 11)),
  ((0, 0), (1, 1)), ((0, 1), (0, 2)), ((0, 3), (1, 2)), ((0, 2), (1, 2)), ((1, 3), (2, 2)),
  ((1, 1), (2, 2)), ((1, 2), (2, 2)), ((0, 4), (1, 5)), ((1, 4), (2, 4)), ((1, 5), (2, 4)),
  ((2, 1), (3, 2)), ((1, 0), (2, 0)), ((3, 0), (3, 1)), ((2, 0), (3, 1)), ((4, 0), (4, 1)),
  ((7, 1), (6, 0)), ((7, 3), (7, 2)), ((7, 0), (6, 1)), ((7, 2), (6, 1)), ((5, 0), (5, 1)),
  ((6, 0), (5, 1)), ((6, 1), (5, 1)), ((5, 2), (4, 2)), ((4, 1), (4, 2)), ((3, 1), (4, 2)),
  ((5, 1), (4, 2)), ((2, 3), (3, 3)), ((4, 3), (3, 3)), ((3, 2), (3, 3)), ((2, 4), (3, 3)),
  ((2, 2), (3, 3)), ((4, 2), (3, 3)), ((0, 5), (1, 6)), ((0, 7), (0, 6)), ((0, 8), (1, 7)),
  ((0, 6), (1, 7)), ((2, 7), (2, 6)), ((1, 6), (2, 6)), ((1, 7), (2, 6)), ((3, 7), (3, 6)),
  ((6, 7), (5, 7)), ((4, 7), (4, 6)), ((5, 7), (4, 6)), ((2, 5), (3, 5)), ((3, 6), (3, 5)),
  ((4, 6), (3, 5)), ((2, 6), (3, 5)), ((6, 2), (5, 3)), ((7, 4), (6, 4)), ((6, 3), (5, 4)),
  ((6, 4), (5, 4)), ((7, 5), (6, 5)), ((7, 8), (7, 7)), ((7, 6), (6, 6)), ((7, 7), (6, 6)),
  ((5, 6), (5, 5)), ((6, 5), (5, 5)), ((6, 6), (5, 5)), ((3, 4), (4, 4)), ((4, 5), (4, 4)),
  ((5, 3), (4, 4)), ((5, 4), (4, 4)), ((5, 5), (4, 4)), ((3, 5), (4, 4)), ((3, 3), (4, 4)),
  ((5, 24), (4, 24)), ((6, 24), (5, 23)), ((4, 24), (5, 23)), ((3, 24), (4, 23)), ((6, 22), (5, 22)),
  ((6, 23), (5, 22)), ((4, 23), (5, 22)), ((5, 23), (5, 22)), ((7, 23), (7, 22)), ((7, 21), (6, 21)),
  ((7, 22), (6, 21)), ((7, 20), (6, 20)), ((6, 17), (7, 18)), ((4, 17), (5, 17)), ((7, 17), (6, 18)),
  ((5, 17), (6, 18)), ((7, 19), (6, 19)), ((7, 18), (6, 19)), ((6, 18), (6, 19)), ((5, 19), (5, 20)),
  ((6, 20), (5, 20)), ((6, 21), (5, 20)), ((6, 19), (5, 20)), ((5, 21), (4, 22)), ((2, 24), (2, 23)),
  ((3, 23), (3, 22)), ((2, 23), (3, 22)), ((5, 18), (4, 19)), ((3, 17), (2, 18)), ((4, 18), (3, 19)),
  ((2, 18), (3, 19)), ((1, 23), (2, 22)), ((1, 24), (0, 23)), ((0, 22), (1, 22)), ((0, 23), (1, 22)),
  ((1, 21), (2, 21)), ((2, 22), (2, 21)), ((1, 22), (2, 21)), ((0, 20), (0, 21)), ((0, 19), (1, 20)),
  ((0, 21), (1, 20)), ((0, 18), (1, 19)), ((3, 16), (2, 17)), ((0, 16), (1, 16)), ((2, 16), (1, 17)),
  ((1, 16), (1, 17)), ((0, 17), (1, 18)), ((2, 17), (1, 18)), ((1, 17), (1, 18)), ((3, 18), (2, 19)),
  ((1, 19), (2, 19)), ((1, 20), (2, 19)), ((1, 18), (2, 19)), ((2, 20), (3, 20)), ((4, 19), (3, 20)),
  ((3, 19), (3, 20)), ((2, 21), (3, 20)), ((2, 19), (3, 20)), ((3, 21), (4, 21)), ((4, 20), (4, 21)),
  ((4, 22), (4, 21)), ((3, 22), (4, 21)), ((5, 22), (4, 21)), ((5, 20), (4, 21)), ((3, 20), (4, 21)),
  ((7, 32), (6, 31)), ((7, 31), (7, 30)), ((7, 29), (6, 30)), ((7, 30), (6, 30)), ((6, 29), (5, 30)),
  ((6, 31), (5, 30)), ((6, 30), (5, 30)), ((7, 28), (6, 27)), ((6, 28), (5, 28)), ((6, 27), (5, 28)),
  ((5, 31), (4, 30)), ((6, 32), (5, 32)), ((4, 32), (4, 31)), ((5, 32), (4, 31)), ((3, 32), (3, 31)),
  ((0, 31), (1, 32)), ((0, 29), (0, 30)), ((0, 32), (1, 31)), ((0, 30), (1, 31)), ((2, 32), (2, 31)),
  ((1, 32), (2, 31)), ((1, 31), (2, 31)), ((2, 30), (3, 30)), ((3, 31), (3, 30)), ((4, 31), (3, 30)),
  ((2, 31), (3, 30)), ((3, 29), (4, 29)), ((5, 29), (4, 29)), ((4, 30), (4, 29)), ((5, 28), (4, 29)),
  ((5, 30), (4, 29)), ((3, 30), (4, 29)), ((7, 27), (6, 26)), ((7, 25), (7, 26)), ((7, 24), (6, 25)),
  ((7, 26), (6, 25)), ((5, 25), (5, 26)), ((6, 26), (5, 26)), ((6, 25), (5, 26)), ((4, 25), (4, 26)),
  ((1, 25), (2, 25)), ((3, 25), (3, 26)), ((2, 25), (3, 26)), ((5, 27), (4, 27)), ((4, 26), (4, 27)),
  ((3, 26), (4, 27)), ((5, 26), (4, 27)), ((1, 30), (2, 29)), ((0, 28), (1, 28)), ((1, 29), (2, 28)),
  ((1, 28), (2, 28)), ((0, 27), (1, 27)), ((0, 24), (0, 25)), ((0, 26), (1, 26)), ((0, 25), (1, 26)),
  ((2, 26), (2, 27)), ((1, 27), (2, 27)), ((1, 26), (2, 27)), ((3, 27), (3, 28)), ((4, 28), (3, 28)),
  ((2, 29), (3, 28)), ((2, 28), (3, 28)), ((2, 27), (3, 28)), ((4, 27), (3, 28)), ((4, 29), (3, 28))]

theorem board_8_33 : A 8 33 ≤ 4 :=
  checker_sound (kingLayout 8 33) (moves := moves_8_33) (by decide +kernel)

def moves_33_8 : List (Cell × Cell) := [
  ((8, 2), (8, 3)), ((8, 1), (9, 2)), ((8, 3), (9, 2)), ((8, 4), (9, 3)), ((9, 1), (10, 2)),
  ((10, 1), (10, 2)), ((9, 3), (10, 2)), ((9, 2), (10, 2)), ((9, 0), (10, 0)), ((11, 0), (11, 1)),
  ((10, 0), (11, 1)), ((12, 0), (12, 1)), ((15, 1), (14, 0)), ((15, 3), (15, 2)), ((15, 0), (14, 1)),
  ((15, 2), (14, 1)), ((13, 0), (13, 1)), ((14, 0), (13, 1)), ((14, 1), (13, 1)), ((13, 2), (12, 2)),
  ((12, 1), (12, 2)), ((11, 1), (12, 2)), ((13, 1), (12, 2)), ((11, 2), (10, 3)), ((8, 5), (9, 5)),
  ((9, 4), (10, 4)), ((9, 5), (10, 4)), ((14, 2), (13, 3)), ((15, 4), (14, 5)), ((14, 3), (13, 4)),
  ((14, 5), (13, 4)), ((9, 6), (10, 5)), ((8, 6), (9, 7)), ((10, 7), (10, 6)), ((9, 7), (10, 6)),
  ((11, 6), (11, 5)), ((10, 5), (11, 5)), ((10, 6), (11, 5)), ((12, 7), (11, 7)), ((13, 7), (12, 6)),
  ((11, 7), (12, 6)), ((14, 7), (13, 6)), ((16, 4), (15, 5)), ((16, 7), (16, 6)), ((16, 5), (15, 6)),
  ((16, 6), (15, 6)), ((15, 7), (14, 6)), ((15, 5), (14, 6)), ((15, 6), (14, 6)), ((14, 4), (13, 5)),
  ((13, 6), (13, 5)), ((12, 6), (13, 5)), ((14, 6), (13, 5)), ((12, 5), (12, 4)), ((13, 3), (12, 4)),
  ((13, 4), (12, 4)), ((11, 5), (12, 4)), ((13, 5), (12, 4)), ((12, 3), (11, 3)), ((11, 4), (11, 3)),
  ((10, 3), (11, 3)), ((10, 4), (11, 3)), ((10, 2), (11, 3)), ((12, 2), (11, 3)), ((12, 4), (11, 3)),
  ((0, 0), (1, 1)), ((1, 0), (2, 0)), ((3, 0), (2, 1)), ((2, 0), (2, 1)), ((3, 1), (2, 2)),
  ((1, 1), (2, 2)), ((2, 1), (2, 2)), ((4, 0), (5, 1)), ((4, 1), (4, 2)), ((5, 1), (4, 2)),
  ((1, 2), (2, 3)), ((0, 1), (0, 2)), ((0, 3), (1, 3)), ((0, 2), (1, 3)), ((0, 4), (1, 4)),
  ((1, 7), (0, 6)), ((3, 7), (2, 7)), ((0, 7), (1, 6)), ((2, 7), (1, 6)), ((0, 5), (1, 5)),
  ((0, 6), (1, 5)), ((1, 6), (1, 5)), ((2, 5), (2, 4)), ((1, 4), (2, 4)), ((1, 3), (2, 4)),
  ((1, 5), (2, 4)), ((3, 2), (3, 3)), ((3, 4), (3, 3)), ((2, 3), (3, 3)), ((4, 2), (3, 3)),
  ((2, 2), (3, 3)), ((2, 4), (3, 3)), ((5, 0), (6, 1)), ((7, 0), (6, 0)), ((8, 0), (7, 1)),
  ((6, 0), (7, 1)), ((7, 2), (6, 2)), ((6, 1), (6, 2)), ((7, 1), (6, 2)), ((7, 3), (6, 3)),
  ((7, 6), (7, 5)), ((7, 4), (6, 4)), ((7, 5), (6, 4)), ((5, 2), (5, 3)), ((6, 3), (5, 3)),
  ((6, 4), (5, 3)), ((6, 2), (5, 3)), ((2, 6), (3, 5)), ((4, 7), (4, 6)), ((3, 6), (4, 5)),
  ((4, 6), (4, 5)), ((5, 7), (5, 6)), ((8, 7), (7, 7)), ((6, 7), (6, 6)), ((7, 7), (6, 6)),
  ((6, 5), (5, 5)), ((5, 6), (5, 5)), ((6, 6), (5, 5)), ((4, 3), (4, 4)), ((5, 4), (4, 4)),
  ((3, 5), (4, 4)), ((4, 5), (4, 4)), ((5, 5), (4, 4)), ((5, 3), (4, 4)), ((3, 3), (4, 4)),
  ((24, 5), (24, 4)), ((24, 6), (23, 5)), ((24, 4), (23, 5)), ((24, 3), (23, 4)), ((22, 6), (22, 5)),
  ((23, 6), (22, 5)), ((23, 4), (22, 5)), ((23, 5), (22, 5)), ((23, 7), (22, 7)), ((21, 7), (21, 6)),
  ((22, 7), (21, 6)), ((20, 7), (20, 6)), ((17, 6), (18, 7)), ((17, 4), (17, 5)), ((17, 7), (18, 6)),
  ((17, 5), (18, 6)), ((19, 7), (19, 6)), ((18, 7), (19, 6)), ((18, 6), (19, 6)), ((19, 5), (20, 5)),
  ((20, 6), (20, 5)), ((21, 6), (20, 5)), ((19, 6), (20, 5)), ((21, 5), (22, 4)), ((24, 2), (23, 2)),
  ((23, 3), (22, 3)), ((23, 2), (22, 3)), ((18, 5), (19, 4)), ((17, 3), (18, 2)), ((18, 4), (19, 3)),
  ((18, 2), (19, 3)), ((23, 1), (22, 2)), ((24, 1), (23, 0)), ((22, 0), (22, 1)), ((23, 0), (22, 1)),
  ((21, 1), (21, 2)), ((22, 2), (21, 2)), ((22, 1), (21, 2)), ((20, 0), (21, 0)), ((19, 0), (20, 1)),
  ((21, 0), (20, 1)), ((18, 0), (19, 1)), ((16, 3), (17, 2)), ((16, 0), (16, 1)), ((16, 2), (17, 1)),
  ((16, 1), (17, 1)), ((17, 0), (18, 1)), ((17, 2), (18, 1)), ((17, 1), (18, 1)), ((18, 3), (19, 2)),
  ((19, 1), (19, 2)), ((20, 1), (19, 2)), ((18, 1), (19, 2)), ((20, 2), (20, 3)), ((19, 4), (20, 3)),
  ((19, 3), (20, 3)), ((21, 2), (20, 3)), ((19, 2), (20, 3)), ((21, 3), (21, 4)), ((20, 4), (21, 4)),
  ((22, 4), (21, 4)), ((22, 3), (21, 4)), ((22, 5), (21, 4)), ((20, 5), (21, 4)), ((20, 3), (21, 4)),
  ((32, 7), (31, 6)), ((31, 7), (30, 7)), ((29, 7), (30, 6)), ((30, 7), (30, 6)), ((29, 6), (30, 5)),
  ((31, 6), (30, 5)), ((30, 6), (30, 5)), ((28, 7), (27, 6)), ((28, 6), (28, 5)), ((27, 6), (28, 5)),
  ((31, 5), (30, 4)), ((32, 6), (32, 5)), ((32, 4), (31, 4)), ((32, 5), (31, 4)), ((32, 3), (31, 3)),
  ((31, 0), (32, 1)), ((29, 0), (30, 0)), ((32, 0), (31, 1)), ((30, 0), (31, 1)), ((32, 2), (31, 2)),
  ((32, 1), (31, 2)), ((31, 1), (31, 2)), ((30, 2), (30, 3)), ((31, 3), (30, 3)), ((31, 4), (30, 3)),
  ((31, 2), (30, 3)), ((29, 3), (29, 4)), ((29, 5), (29, 4)), ((30, 4), (29, 4)), ((28, 5), (29, 4)),
  ((30, 5), (29, 4)), ((30, 3), (29, 4)), ((27, 7), (26, 6)), ((25, 7), (26, 7)), ((24, 7), (25, 6)),
  ((26, 7), (25, 6)), ((25, 5), (26, 5)), ((26, 6), (26, 5)), ((25, 6), (26, 5)), ((25, 4), (26, 4)),
  ((25, 1), (25, 2)), ((25, 3), (26, 3)), ((25, 2), (26, 3)), ((27, 5), (27, 4)), ((26, 4), (27, 4)),
  ((26, 3), (27, 4)), ((26, 5), (27, 4)), ((30, 1), (29, 2)), ((28, 0), (28, 1)), ((29, 1), (28, 2)),
  ((28, 1), (28, 2)), ((27, 0), (27, 1)), ((24, 0), (25, 0)), ((26, 0), (26, 1)), ((25, 0), (26, 1)),
  ((26, 2), (27, 2)), ((27, 1), (27, 2)), ((26, 1), (27, 2)), ((27, 3), (28, 3)), ((28, 4), (28, 3)),
  ((29, 2), (28, 3)), ((28, 2), (28, 3)), ((27, 2), (28, 3)), ((27, 4), (28, 3)), ((29, 4), (28, 3))]

theorem board_33_8 : A 33 8 ≤ 4 :=
  checker_sound (kingLayout 33 8) (moves := moves_33_8) (by decide +kernel)

def moves_8_8 : List (Cell × Cell) := [
  ((0, 5), (1, 4)), ((1, 3), (2, 4)), ((1, 4), (2, 4)), ((0, 7), (0, 6)), ((0, 4), (1, 5)),
  ((0, 6), (1, 5)), ((3, 7), (2, 6)), ((1, 6), (2, 5)), ((2, 6), (2, 5)), ((1, 5), (2, 5)),
  ((2, 3), (3, 3)), ((0, 0), (1, 1)), ((0, 2), (0, 3)), ((0, 1), (1, 2)), ((0, 3), (1, 2)),
  ((1, 0), (2, 1)), ((1, 1), (2, 1)), ((1, 2), (2, 1)), ((5, 0), (4, 0)), ((2, 0), (3, 1)),
  ((4, 0), (3, 1)), ((3, 0), (4, 1)), ((2, 2), (3, 2)), ((4, 1), (3, 2)), ((3, 1), (3, 2)),
  ((2, 1), (3, 2)), ((5, 1), (4, 2)), ((6, 0), (6, 1)), ((7, 0), (7, 1)), ((7, 2), (6, 2)),
  ((7, 1), (6, 2)), ((5, 3), (5, 2)), ((6, 1), (5, 2)), ((6, 2), (5, 2)), ((7, 3), (6, 3)),
  ((6, 4), (5, 4)), ((6, 3), (5, 4)), ((4, 4), (4, 3)), ((4, 2), (4, 3)), ((5, 4), (4, 3)),
  ((5, 2), (4, 3)), ((3, 2), (4, 3)), ((1, 7), (2, 7)), ((4, 7), (3, 6)), ((2, 7), (3, 6)),
  ((5, 7), (4, 6)), ((7, 4), (6, 5)), ((7, 5), (7, 6)), ((7, 7), (6, 6)), ((7, 6), (6, 6)),
  ((6, 7), (5, 6)), ((6, 5), (5, 6)), ((6, 6), (5, 6)), ((5, 5), (4, 5)), ((4, 6), (4, 5)),
  ((3, 6), (4, 5)), ((5, 6), (4, 5)), ((3, 5), (3, 4)), ((3, 3), (3, 4)), ((2, 4), (3, 4)),
  ((2, 5), (3, 4)), ((4, 5), (3, 4)), ((4, 3), (3, 4))]

theorem board_8_8 : A 8 8 ≤ 1 :=
  checker_sound (kingLayout 8 8) (moves := moves_8_8) (by decide +kernel)

def moves_33_33 : List (Cell × Cell) := [
  ((0, 0), (0, 1)), ((1, 1), (1, 2)), ((0, 1), (1, 2)), ((0, 2), (1, 3)), ((0, 3), (1, 3)),
  ((0, 4), (1, 3)), ((1, 2), (1, 3)), ((0, 5), (1, 4)), ((0, 7), (1, 6)), ((0, 6), (1, 5)),
  ((1, 6), (1, 5)), ((5, 0), (5, 1)), ((1, 0), (2, 0)), ((4, 0), (3, 1)), ((2, 0), (3, 1)),
  ((4, 1), (4, 2)), ((5, 1), (4, 2)), ((3, 1), (4, 2)), ((3, 0), (2, 1)), ((2, 2), (3, 2)),
  ((2, 1), (3, 2)), ((5, 2), (4, 3)), ((2, 3), (3, 3)), ((4, 3), (3, 3)), ((3, 2), (3, 3)),
  ((4, 2), (3, 3)), ((0, 8), (1, 7)), ((2, 7), (2, 6)), ((1, 7), (2, 6)), ((6, 3), (5, 3)),
  ((6, 6), (6, 5)), ((6, 4), (5, 5)), ((6, 5), (5, 5)), ((5, 4), (4, 4)), ((5, 3), (4, 4)),
  ((5, 5), (4, 4)), ((5, 6), (4, 5)), ((1, 8), (2, 8)), ((3, 8), (3, 7)), ((2, 8), (3, 7)),
  ((5, 8), (4, 7)), ((4, 9), (4, 8)), ((5, 10), (5, 9)), ((6, 9), (6, 8)), ((5, 9), (6, 8)),
  ((6, 7), (5, 7)), ((4, 8), (5, 7)), ((6, 8), (5, 7)), ((3, 6), (4, 6)), ((4, 7), (4, 6)),
  ((3, 7), (4, 6)), ((5, 7), (4, 6)), ((3, 4), (3, 5)), ((4, 5), (3, 5)), ((2, 6), (3, 5)),
  ((4, 4), (3, 5)), ((4, 6), (3, 5)), ((2, 5), (2, 4)), ((1, 4), (2, 4)), ((1, 5), (2, 4)),
  ((1, 3), (2, 4)), ((3, 3), (2, 4)), ((3, 5), (2, 4)), ((0, 19), (0, 20)), ((0, 21), (1, 20)),
  ((0, 20), (1, 20)), ((1, 19), (2, 20)), ((1, 21), (2, 21)), ((2, 20), (2, 21)), ((1, 20), (2, 21)),
  ((1, 22), (2, 22)), ((0, 23), (0, 22)), ((0, 24), (1, 23)), ((0, 22), (1, 23)), ((2, 26), (1, 25)),
  ((0, 26), (1, 26)), ((3, 25), (2, 25)), ((1, 26), (2, 25)), ((0, 25), (1, 24)), ((1, 25), (1, 24)),
  ((2, 25), (1, 24)), ((4, 25), (3, 24)), ((2, 24), (2, 23)), ((3, 24), (2, 23)), ((1, 23), (2, 23)),
  ((1, 24), (2, 23)), ((2, 19), (3, 20)), ((2, 18), (3, 19)), ((5, 19), (4, 20)), ((3, 19), (4, 20)),
  ((4, 18), (4, 19)), ((6, 17), (5, 18)), ((9, 17), (8, 17)), ((8, 18), (7, 18)), ((8, 17), (7, 18)),
  ((7, 19), (6, 19)), ((5, 18), (6, 19)), ((7, 18), (6, 19)), ((7, 21), (7, 22)), ((7, 20), (6, 21)),
  ((7, 22), (6, 21)), ((6, 20), (5, 20)), ((4, 19), (5, 20)), ((6, 21), (5, 20)), ((6, 19), (5, 20)),
  ((7, 23), (6, 22)), ((6, 25), (7, 24)), ((6, 24), (6, 23)), ((7, 24), (6, 23)), ((5, 21), (5, 22)),
  ((6, 22), (5, 22)), ((6, 23), (5, 22)), ((3, 21), (4, 21)), ((3, 20), (4, 21)), ((4, 20), (4, 21)),
  ((5, 22), (4, 21)), ((5, 20), (4, 21)), ((5, 25), (5, 24)), ((4, 24), (4, 23)), ((5, 23), (4, 23)),
  ((5, 24), (4, 23)), ((3, 23), (3, 22)), ((4, 22), (3, 22)), ((2, 22), (3, 22)), ((4, 23), (3, 22)),
  ((2, 21), (3, 22)), ((2, 23), (3, 22)), ((4, 21), (3, 22)), ((0, 9), (0, 10)), ((3, 9), (2, 9)),
  ((1, 9), (1, 10)), ((2, 9), (1, 10)), ((0, 12), (1, 11)), ((0, 10), (1, 11)), ((1, 10), (1, 11)),
  ((0, 11), (1, 12)), ((3, 10), (2, 10)), ((4, 10), (3, 11)), ((2, 10), (3, 11)), ((1, 13), (2, 12)),
  ((1, 12), (2, 12)), ((3, 11), (2, 12)), ((1, 11), (2, 12)), ((0, 13), (1, 14)), ((0, 14), (1, 14)),
  ((0, 15), (1, 14)), ((0, 16), (1, 15)), ((2, 13), (2, 14)), ((1, 15), (2, 14)), ((1, 14), (2, 14)),
  ((2, 11), (3, 12)), ((6, 10), (5, 11)), ((4, 11), (4, 12)), ((5, 11), (4, 12)), ((4, 13), (3, 13)),
  ((3, 12), (3, 13)), ((4, 12), (3, 13)), ((2, 14), (3, 13)), ((2, 12), (3, 13)), ((0, 17), (0, 18)),
  ((1, 18), (1, 17)), ((0, 18), (1, 17)), ((3, 18), (2, 17)), ((1, 16), (2, 16)), ((2, 17), (2, 16)),
  ((1, 17), (2, 16)), ((3, 17), (3, 16)), ((6, 18), (5, 17)), ((4, 17), (4, 16)), ((5, 17), (4, 16)),
  ((2, 15), (3, 15)), ((3, 16), (3, 15)), ((4, 16), (3, 15)), ((2, 16), (3, 15)), ((5, 14), (4, 15)),
  ((6, 14), (6, 13)), ((5, 12), (5, 13)), ((6, 13), (5, 13)), ((7, 16), (6, 15)), ((8, 16), (7, 15)),
  ((7, 17), (6, 16)), ((7, 15), (6, 16)), ((5, 16), (5, 15)), ((6, 15), (5, 15)), ((6, 16), (5, 15)),
  ((3, 14), (4, 14)), ((4, 15), (4, 14)), ((5, 13), (4, 14)), ((5, 15), (4, 14)), ((3, 15), (4, 14)),
  ((3, 13), (4, 14)), ((0, 32), (1, 32)), ((1, 31), (2, 31)), ((1, 32), (2, 31)), ((2, 32), (3, 31)),
  ((3, 32), (3, 31)), ((4, 32), (3, 31)), ((2, 31), (3, 31)), ((5, 32), (4, 31)), ((7, 32), (6, 31)),
  ((6, 32), (5, 31)), ((6, 31), (5, 31)), ((0, 27), (1, 27)), ((0, 31), (0, 30)), ((0, 28), (1, 29)),
  ((0, 30), (1, 29)), ((1, 28), (2, 28)), ((1, 27), (2, 28)), ((1, 29), (2, 28)), ((0, 29), (1, 30)),
  ((2, 30), (2, 29)), ((1, 30), (2, 29)), ((2, 27), (3, 28)), ((3, 30), (3, 29)), ((3, 28), (3, 29)),
  ((2, 29), (3, 29)), ((2, 28), (3, 29)), ((8, 32), (7, 31)), ((7, 30), (6, 30)), ((7, 31), (6, 30)),
  ((3, 26), (3, 27)), ((6, 26), (5, 26)), ((4, 26), (5, 27)), ((5, 26), (5, 27)), ((4, 27), (4, 28)),
  ((3, 27), (4, 28)), ((5, 27), (4, 28)), ((6, 27), (5, 28)), ((8, 31), (8, 30)), ((8, 29), (7, 29)),
  ((8, 30), (7, 29)), ((8, 27), (7, 28)), ((9, 28), (8, 28)), ((10, 27), (9, 27)), ((9, 26), (8, 26)),
  ((9, 27), (8, 26)), ((7, 26), (7, 27)), ((8, 28), (7, 27)), ((8, 26), (7, 27)), ((6, 29), (6, 28)),
  ((7, 28), (6, 28)), ((7, 29), (6, 28)), ((7, 27), (6, 28)), ((4, 29), (5, 29)), ((5, 28), (5, 29)),
  ((6, 30), (5, 29)), ((4, 28), (5, 29)), ((6, 28), (5, 29)), ((5, 30), (4, 30)), ((4, 31), (4, 30)),
  ((5, 31), (4, 30)), ((3, 31), (4, 30)), ((3, 29), (4, 30)), ((5, 29), (4, 30)), ((13, 0), (12, 0)),
  ((11, 0), (12, 1)), ((12, 0), (12, 1)), ((13, 1), (12, 2)), ((11, 1), (11, 2)), ((12, 2), (11, 2)),
  ((12, 1), (11, 2)), ((10, 1), (10, 2)), ((9, 0), (10, 0)), ((8, 0), (9, 1)), ((10, 0), (9, 1)),
  ((6, 2), (7, 1)), ((6, 0), (6, 1)), ((7, 3), (7, 2)), ((6, 1), (7, 2)), ((7, 0), (8, 1)),
  ((7, 1), (8, 1)), ((7, 2), (8, 1)), ((7, 4), (8, 3)), ((8, 2), (9, 2)), ((8, 3), (9, 2)),
  ((9, 1), (9, 2)), ((8, 1), (9, 2)), ((13, 2), (12, 3)), ((14, 2), (13, 3)), ((13, 5), (12, 4)),
  ((13, 3), (12, 4)), ((14, 4), (13, 4)), ((15, 6), (14, 5)), ((15, 9), (15, 8)), ((14, 8), (14, 7)),
  ((15, 8), (14, 7)), ((13, 7), (13, 6)), ((14, 5), (13, 6)), ((14, 7), (13, 6)), ((11, 7), (10, 7)),
  ((12, 7), (11, 6)), ((10, 7), (11, 6)), ((12, 6), (12, 5)), ((13, 4), (12, 5)), ((11, 6), (12, 5)),
  ((13, 6), (12, 5)), ((9, 7), (10, 6)), ((7, 6), (8, 7)), ((8, 6), (9, 6)), ((8, 7), (9, 6)),
  ((11, 5), (10, 5)), ((10, 6), (10, 5)), ((9, 6), (10, 5)), ((11, 3), (11, 4)), ((12, 3), (11, 4)),
  ((12, 4), (11, 4)), ((10, 5), (11, 4)), ((12, 5), (11, 4)), ((7, 5), (8, 5)), ((8, 4), (9, 4)),
  ((9, 5), (9, 4)), ((8, 5), (9, 4)), ((9, 3), (10, 3)), ((10, 4), (10, 3)), ((10, 2), (10, 3)),
  ((9, 4), (10, 3)), ((11, 2), (10, 3)), ((9, 2), (10, 3)), ((11, 4), (10, 3)), ((7, 7), (8, 8)),
  ((9, 8), (8, 9)), ((8, 8), (8, 9)), ((11, 8), (10, 9)), ((8, 10), (9, 10)), ((10, 9), (9, 10)),
  ((8, 9), (9, 10)), ((7, 8), (7, 9)), ((6, 11), (7, 10)), ((7, 9), (7, 10)), ((6, 12), (7, 11)),
  ((7, 12), (8, 11)), ((7, 11), (8, 11)), ((7, 10), (8, 11)), ((7, 13), (8, 12)), ((7, 14), (8, 13)),
  ((8, 14), (9, 13)), ((8, 13), (9, 13)), ((9, 16), (9, 15)), ((8, 15), (9, 14)), ((9, 15), (9, 14)),
  ((12, 13), (11, 13)), ((10, 17), (10, 16)), ((11, 16), (11, 15)), ((10, 16), (11, 15)), ((12, 16), (12, 15)),
  ((10, 15), (11, 14)), ((12, 15), (11, 14)), ((11, 15), (11, 14)), ((10, 14), (10, 13)), ((11, 13), (10, 13)),
  ((9, 14), (10, 13)), ((11, 14), (10, 13)), ((10, 12), (9, 12)), ((8, 12), (9, 12)), ((9, 13), (9, 12)),
  ((8, 11), (9, 12)), ((10, 13), (9, 12)), ((10, 8), (9, 9)), ((11, 9), (10, 10)), ((9, 9), (10, 10)),
  ((14, 9), (13, 8)), ((15, 11), (14, 11)), ((14, 10), (13, 10)), ((14, 11), (13, 10)), ((12, 8), (12, 9)),
  ((13, 8), (12, 9)), ((13, 10), (12, 9)), ((13, 9), (12, 10)), ((14, 12), (13, 11)), ((13, 12), (12, 11)),
  ((13, 11), (12, 11)), ((11, 11), (11, 10)), ((12, 10), (11, 10)), ((12, 11), (11, 10)), ((12, 9), (11, 10)),
  ((12, 12), (11, 12)), ((9, 11), (10, 11)), ((11, 12), (10, 11)), ((10, 10), (10, 11)), ((9, 10), (10, 11)),
  ((11, 10), (10, 11)), ((9, 12), (10, 11)), ((7, 25), (8, 24)), ((8, 23), (9, 24)), ((8, 24), (9, 24)),
  ((8, 21), (9, 22)), ((10, 24), (10, 23)), ((9, 22), (10, 23)), ((9, 24), (10, 23)), ((8, 25), (9, 25)),
  ((11, 26), (10, 25)), ((9, 25), (10, 25)), ((12, 26), (11, 25)), ((12, 25), (11, 24)), ((11, 25), (11, 24)),
  ((10, 25), (11, 24)), ((13, 25), (12, 24)), ((14, 25), (13, 24)), ((14, 24), (13, 23)), ((13, 24), (13, 23)),
  ((16, 23), (15, 23)), ((15, 24), (14, 23)), ((15, 23), (14, 23)), ((13, 20), (13, 21)), ((17, 22), (16, 22)),
  ((16, 21), (15, 21)), ((16, 22), (15, 21)), ((16, 20), (15, 20)), ((15, 22), (14, 21)), ((15, 20), (14, 21)),
  ((15, 21), (14, 21)), ((14, 22), (13, 22)), ((13, 21), (13, 22)), ((14, 23), (13, 22)), ((14, 21), (13, 22)),
  ((12, 22), (12, 23)), ((12, 24), (12, 23)), ((13, 23), (12, 23)), ((11, 24), (12, 23)), ((13, 22), (12, 23)),
  ((8, 22), (9, 23)), ((9, 21), (10, 22)), ((9, 23), (10, 22)), ((9, 18), (8, 19)), ((11, 17), (11, 18)),
  ((10, 18), (10, 19)), ((11, 18), (10, 19)), ((8, 20), (9, 20)), ((8, 19), (9, 20)), ((10, 19), (9, 20)),
  ((9, 19), (10, 20)), ((12, 18), (11, 19)), ((12, 19), (11, 20)), ((11, 19), (11, 20)), ((11, 21), (10, 21)),
  ((10, 20), (10, 21)), ((11, 20), (10, 21)), ((9, 20), (10, 21)), ((12, 20), (12, 21)), ((11, 23), (11, 22)),
  ((12, 21), (11, 22)), ((10, 22), (11, 22)), ((10, 23), (11, 22)), ((10, 21), (11, 22)), ((12, 23), (11, 22)),
  ((9, 32), (10, 32)), ((9, 29), (9, 30)), ((9, 31), (10, 31)), ((9, 30), (10, 31)), ((12, 32), (11, 31)),
  ((10, 32), (11, 31)), ((10, 31), (11, 31)), ((11, 32), (12, 31)), ((10, 29), (10, 30)), ((10, 28), (11, 29)),
  ((10, 30), (11, 29)), ((13, 31), (12, 30)), ((12, 31), (12, 30)), ((11, 29), (12, 30)), ((11, 31), (12, 30)),
  ((13, 32), (14, 31)), ((14, 32), (14, 31)), ((15, 32), (14, 31)), ((16, 32), (15, 31)), ((13, 30), (14, 30)),
  ((15, 31), (14, 30)), ((14, 31), (14, 30)), ((11, 30), (12, 29)), ((10, 26), (11, 27)), ((11, 28), (12, 28)),
  ((11, 27), (12, 28)), ((13, 28), (13, 29)), ((12, 29), (13, 29)), ((12, 28), (13, 29)), ((14, 30), (13, 29)),
  ((12, 30), (13, 29)), ((17, 32), (18, 32)), ((18, 31), (17, 31)), ((18, 32), (17, 31)), ((18, 29), (17, 30)),
  ((16, 31), (16, 30)), ((17, 30), (16, 30)), ((17, 31), (16, 30)), ((17, 29), (16, 29)), ((18, 26), (17, 27)),
  ((17, 28), (16, 28)), ((17, 27), (16, 28)), ((15, 30), (15, 29)), ((16, 29), (15, 29)), ((16, 28), (15, 29)),
  ((16, 30), (15, 29)), ((14, 27), (15, 28)), ((14, 26), (13, 26)), ((12, 27), (13, 27)), ((13, 26), (13, 27)),
  ((16, 25), (15, 26)), ((16, 24), (15, 25)), ((17, 25), (16, 26)), ((15, 25), (16, 26)), ((16, 27), (15, 27)),
  ((15, 26), (15, 27)), ((16, 26), (15, 27)), ((14, 29), (14, 28)), ((15, 28), (14, 28)), ((13, 27), (14, 28)),
  ((15, 27), (14, 28)), ((15, 29), (14, 28)), ((13, 29), (14, 28)), ((12, 14), (13, 14)), ((13, 13), (14, 14)),
  ((14, 13), (14, 14)), ((13, 16), (14, 15)), ((13, 14), (14, 15)), ((14, 14), (14, 15)), ((12, 17), (13, 17)),
  ((13, 15), (14, 16)), ((13, 17), (14, 16)), ((15, 14), (15, 15)), ((14, 17), (15, 16)), ((15, 15), (15, 16)),
  ((14, 16), (15, 16)), ((14, 15), (15, 16)), ((16, 18), (15, 17)), ((13, 18), (13, 19)), ((14, 18), (14, 19)),
  ((13, 19), (14, 19)), ((14, 20), (15, 19)), ((16, 19), (15, 18)), ((15, 19), (15, 18)), ((14, 19), (15, 18)),
  ((15, 12), (15, 13)), ((16, 13), (16, 14)), ((15, 13), (16, 14)), ((18, 12), (17, 13)), ((18, 13), (17, 14)),
  ((17, 13), (17, 14)), ((19, 13), (18, 14)), ((16, 15), (17, 15)), ((18, 14), (17, 15)), ((16, 14), (17, 15)),
  ((17, 14), (17, 15)), ((20, 15), (19, 14)), ((19, 16), (18, 15)), ((19, 14), (18, 15)), ((19, 15), (18, 16)),
  ((20, 18), (19, 17)), ((19, 19), (19, 18)), ((18, 18), (18, 17)), ((19, 17), (18, 17)), ((19, 18), (18, 17)),
  ((17, 17), (17, 16)), ((18, 16), (17, 16)), ((18, 15), (17, 16)), ((18, 17), (17, 16)), ((17, 15), (17, 16)),
  ((17, 20), (17, 19)), ((18, 19), (17, 18)), ((17, 19), (17, 18)), ((16, 16), (16, 17)), ((15, 17), (16, 17)),
  ((17, 18), (16, 17)), ((15, 18), (16, 17)), ((15, 16), (16, 17)), ((17, 16), (16, 17)), ((23, 0), (22, 0)),
  ((23, 3), (23, 2)), ((23, 1), (22, 1)), ((23, 2), (22, 1)), ((20, 0), (21, 1)), ((22, 0), (21, 1)),
  ((22, 1), (21, 1)), ((21, 0), (20, 1)), ((22, 3), (22, 2)), ((22, 4), (21, 3)), ((22, 2), (21, 3)),
  ((19, 1), (20, 2)), ((20, 1), (20, 2)), ((21, 3), (20, 2)), ((21, 1), (20, 2)), ((17, 0), (18, 1)),
  ((18, 0), (18, 1)), ((19, 0), (18, 1)), ((16, 0), (17, 1)), ((19, 2), (18, 2)), ((17, 1), (18, 2)),
  ((18, 1), (18, 2)), ((21, 2), (20, 3)), ((22, 6), (21, 5)), ((21, 4), (20, 4)), ((21, 5), (20, 4)),
  ((19, 4), (19, 3)), ((20, 3), (19, 3)), ((20, 4), (19, 3)), ((18, 2), (19, 3)), ((20, 2), (19, 3)),
  ((15, 0), (14, 0)), ((14, 1), (15, 1)), ((14, 0), (15, 1)), ((14, 3), (15, 2)), ((16, 1), (16, 2)),
  ((15, 2), (16, 2)), ((15, 1), (16, 2)), ((15, 3), (16, 3)), ((14, 6), (15, 5)), ((15, 4), (16, 4)),
  ((15, 5), (16, 4)), ((17, 2), (17, 3)), ((16, 3), (17, 3)), ((16, 4), (17, 3)), ((16, 2), (17, 3)),
  ((18, 5), (17, 4)), ((18, 6), (19, 6)), ((20, 5), (19, 5)), ((19, 6), (19, 5)), ((16, 7), (17, 6)),
  ((16, 8), (17, 7)), ((15, 7), (16, 6)), ((17, 7), (16, 6)), ((16, 5), (17, 5)), ((17, 6), (17, 5)),
  ((16, 6), (17, 5)), ((18, 3), (18, 4)), ((17, 4), (18, 4)), ((19, 5), (18, 4)), ((17, 5), (18, 4)),
  ((17, 3), (18, 4)), ((19, 3), (18, 4)), ((25, 7), (24, 8)), ((24, 9), (23, 8)), ((24, 8), (23, 8)),
  ((24, 11), (23, 10)), ((22, 8), (22, 9)), ((23, 10), (22, 9)), ((23, 8), (22, 9)), ((24, 7), (23, 7)),
  ((21, 6), (22, 7)), ((23, 7), (22, 7)), ((20, 6), (21, 7)), ((20, 7), (21, 8)), ((21, 7), (21, 8)),
  ((22, 7), (21, 8)), ((19, 7), (20, 8)), ((18, 7), (19, 8)), ((18, 8), (19, 9)), ((19, 8), (19, 9)),
  ((16, 9), (17, 9)), ((17, 8), (18, 9)), ((17, 9), (18, 9)), ((19, 12), (19, 11)), ((15, 10), (16, 10)),
  ((16, 11), (17, 11)), ((16, 10), (17, 11)), ((16, 12), (17, 12)), ((17, 10), (18, 11)), ((17, 12), (18, 11)),
  ((17, 11), (18, 11)), ((18, 10), (19, 10)), ((19, 11), (19, 10)), ((18, 9), (19, 10)), ((18, 11), (19, 10)),
  ((20, 10), (20, 9)), ((20, 8), (20, 9)), ((19, 9), (20, 9)), ((21, 8), (20, 9)), ((19, 10), (20, 9)),
  ((24, 10), (23, 9)), ((23, 11), (22, 10)), ((23, 9), (22, 10)), ((23, 14), (24, 13)), ((21, 15), (21, 14)),
  ((22, 14), (22, 13)), ((21, 14), (22, 13)), ((24, 12), (23, 12)), ((24, 13), (23, 12)), ((22, 13), (23, 12)),
  ((23, 13), (22, 12)), ((20, 14), (21, 13)), ((20, 13), (21, 12)), ((21, 13), (21, 12)), ((21, 11), (22, 11)),
  ((22, 12), (22, 11)), ((21, 12), (22, 11)), ((23, 12), (22, 11)), ((20, 12), (20, 11)), ((21, 9), (21, 10)),
  ((20, 11), (21, 10)), ((22, 10), (21, 10)), ((22, 9), (21, 10)), ((22, 11), (21, 10)), ((20, 9), (21, 10)),
  ((25, 25), (24, 24)), ((23, 24), (24, 23)), ((24, 24), (24, 23)), ((21, 24), (22, 23)), ((24, 22), (23, 22)),
  ((22, 23), (23, 22)), ((24, 23), (23, 22)), ((25, 24), (25, 23)), ((26, 21), (25, 22)), ((25, 23), (25, 22)),
  ((26, 20), (25, 21)), ((25, 20), (24, 21)), ((25, 21), (24, 21)), ((25, 22), (24, 21)), ((25, 19), (24, 20)),
  ((25, 18), (24, 19)), ((24, 18), (23, 19)), ((24, 19), (23, 19)), ((23, 16), (23, 17)), ((24, 17), (23, 18)),
  ((23, 17), (23, 18)), ((20, 19), (21, 19)), ((22, 15), (22, 16)), ((21, 16), (21, 17)), ((22, 16), (21, 17)),
  ((20, 16), (20, 17)), ((22, 17), (21, 18)), ((20, 17), (21, 18)), ((21, 17), (21, 18)), ((22, 18), (22, 19)),
  ((21, 19), (22, 19)), ((23, 18), (22, 19)), ((21, 18), (22, 19)), ((22, 20), (23, 20)), ((24, 20), (23, 20)),
  ((23, 19), (23, 20)), ((24, 21), (23, 20)), ((22, 19), (23, 20)), ((22, 24), (23, 23)), ((21, 23), (22, 22)),
  ((23, 23), (22, 22)), ((18, 23), (19, 24)), ((17, 21), (18, 21)), ((18, 22), (19, 22)), ((18, 21), (19, 22)),
  ((20, 24), (20, 23)), ((19, 24), (20, 23)), ((19, 22), (20, 23)), ((19, 23), (20, 22)), ((18, 20), (19, 21)),
  ((19, 20), (20, 21)), ((19, 21), (20, 21)), ((21, 21), (21, 22)), ((20, 22), (21, 22)), ((20, 21), (21, 22)),
  ((20, 23), (21, 22)), ((20, 20), (21, 20)), ((23, 21), (22, 21)), ((21, 20), (22, 21)), ((22, 22), (22, 21)),
  ((23, 22), (22, 21)), ((21, 22), (22, 21)), ((23, 20), (22, 21)), ((19, 32), (20, 32)), ((21, 32), (20, 31)),
  ((20, 32), (20, 31)), ((19, 31), (20, 30)), ((21, 31), (21, 30)), ((20, 30), (21, 30)), ((20, 31), (21, 30)),
  ((22, 31), (22, 30)), ((23, 32), (22, 32)), ((24, 32), (23, 31)), ((22, 32), (23, 31)), ((26, 30), (25, 31)),
  ((26, 32), (26, 31)), ((25, 29), (25, 30)), ((26, 31), (25, 30)), ((25, 32), (24, 31)), ((25, 31), (24, 31)),
  ((25, 30), (24, 31)), ((25, 28), (24, 29)), ((24, 30), (23, 30)), ((24, 29), (23, 30)), ((23, 31), (23, 30)),
  ((24, 31), (23, 30)), ((19, 30), (20, 29)), ((18, 30), (19, 29)), ((19, 27), (20, 28)), ((19, 29), (20, 28)),
  ((18, 28), (19, 28)), ((17, 26), (18, 27)), ((17, 23), (17, 24)), ((18, 24), (18, 25)), ((17, 24), (18, 25)),
  ((19, 25), (19, 26)), ((18, 27), (19, 26)), ((18, 25), (19, 26)), ((21, 25), (22, 25)), ((20, 25), (21, 26)),
  ((22, 25), (21, 26)), ((20, 26), (20, 27)), ((19, 28), (20, 27)), ((21, 26), (20, 27)), ((19, 26), (20, 27)),
  ((23, 25), (22, 26)), ((25, 26), (24, 25)), ((24, 26), (23, 26)), ((24, 25), (23, 26)), ((21, 27), (22, 27)),
  ((22, 26), (22, 27)), ((23, 26), (22, 27)), ((21, 29), (21, 28)), ((20, 29), (21, 28)), ((20, 28), (21, 28)),
  ((22, 27), (21, 28)), ((20, 27), (21, 28)), ((25, 27), (24, 27)), ((23, 27), (23, 28)), ((24, 28), (23, 28)),
  ((24, 27), (23, 28)), ((22, 28), (22, 29)), ((23, 29), (22, 29)), ((22, 30), (22, 29)), ((23, 28), (22, 29)),
  ((21, 30), (22, 29)), ((23, 30), (22, 29)), ((21, 28), (22, 29)), ((32, 0), (31, 0)), ((31, 1), (30, 1)),
  ((31, 0), (30, 1)), ((28, 0), (29, 1)), ((29, 0), (29, 1)), ((30, 0), (29, 1)), ((30, 1), (29, 1)),
  ((27, 0), (28, 1)), ((25, 0), (26, 1)), ((26, 0), (27, 1)), ((26, 1), (27, 1)), ((32, 5), (31, 5)),
  ((32, 1), (32, 2)), ((32, 4), (31, 3)), ((32, 2), (31, 3)), ((31, 4), (30, 4)), ((31, 5), (30, 4)),
  ((31, 3), (30, 4)), ((32, 3), (31, 2)), ((30, 2), (30, 3)), ((31, 2), (30, 3)), ((30, 5), (29, 4)),
  ((29, 2), (29, 3)), ((29, 4), (29, 3)), ((30, 3), (29, 3)), ((30, 4), (29, 3)), ((24, 0), (25, 1)),
  ((25, 2), (26, 2)), ((25, 1), (26, 2)), ((29, 6), (29, 5)), ((26, 6), (27, 6)), ((28, 6), (27, 5)),
  ((27, 6), (27, 5)), ((28, 5), (28, 4)), ((29, 5), (28, 4)), ((27, 5), (28, 4)), ((26, 5), (27, 4)),
  ((24, 1), (24, 2)), ((24, 3), (25, 3)), ((24, 2), (25, 3)), ((24, 5), (25, 4)), ((23, 4), (24, 4)),
  ((22, 5), (23, 5)), ((23, 6), (24, 6)), ((23, 5), (24, 6)), ((25, 6), (25, 5)), ((24, 4), (25, 5)),
  ((24, 6), (25, 5)), ((26, 3), (26, 4)), ((25, 4), (26, 4)), ((25, 3), (26, 4)), ((25, 5), (26, 4)),
  ((28, 3), (27, 3)), ((27, 4), (27, 3)), ((26, 2), (27, 3)), ((28, 4), (27, 3)), ((26, 4), (27, 3)),
  ((27, 2), (28, 2)), ((28, 1), (28, 2)), ((27, 1), (28, 2)), ((29, 1), (28, 2)), ((29, 3), (28, 2)),
  ((27, 3), (28, 2)), ((32, 23), (32, 22)), ((29, 23), (30, 23)), ((31, 23), (31, 22)), ((30, 23), (31, 22)),
  ((32, 20), (31, 21)), ((32, 22), (31, 21)), ((31, 22), (31, 21)), ((32, 21), (31, 20)), ((29, 22), (30, 22)),
  ((28, 22), (29, 21)), ((30, 22), (29, 21)), ((31, 19), (30, 20)), ((31, 20), (30, 20)), ((29, 21), (30, 20)),
  ((31, 21), (30, 20)), ((32, 17), (31, 18)), ((32, 18), (31, 18)), ((32, 19), (31, 18)), ((32, 16), (31, 17)),
  ((30, 19), (30, 18)), ((31, 17), (30, 18)), ((31, 18), (30, 18)), ((30, 21), (29, 20)), ((26, 22), (27, 21)),
  ((28, 21), (28, 20)), ((27, 21), (28, 20)), ((28, 19), (29, 19)), ((29, 20), (29, 19)), ((28, 20), (29, 19)),
  ((30, 18), (29, 19)), ((30, 20), (29, 19)), ((32, 15), (32, 14)), ((31, 14), (31, 15)), ((32, 14), (31, 15)),
  ((29, 14), (30, 15)), ((31, 16), (30, 16)), ((30, 15), (30, 16)), ((31, 15), (30, 16)), ((29, 15), (29, 16)),
  ((26, 14), (27, 15)), ((28, 15), (28, 16)), ((27, 15), (28, 16)), ((30, 17), (29, 17)), ((29, 16), (29, 17)),
  ((28, 16), (29, 17)), ((30, 16), (29, 17)), ((27, 18), (28, 17)), ((26, 18), (26, 19)), ((27, 20), (27, 19)),
  ((26, 19), (27, 19)), ((25, 16), (26, 17)), ((24, 16), (25, 17)), ((25, 15), (26, 16)), ((25, 17), (26, 16)),
  ((27, 16), (27, 17)), ((26, 17), (27, 17)), ((26, 16), (27, 17)), ((29, 18), (28, 18)), ((28, 17), (28, 18)),
  ((27, 19), (28, 18)), ((27, 17), (28, 18)), ((29, 17), (28, 18)), ((29, 19), (28, 18)), ((32, 13), (32, 12)),
  ((32, 11), (31, 12)), ((32, 12), (31, 12)), ((31, 13), (30, 12)), ((31, 11), (30, 11)), ((30, 12), (30, 11)),
  ((31, 12), (30, 11)), ((31, 10), (30, 10)), ((32, 9), (32, 10)), ((32, 8), (31, 9)), ((32, 10), (31, 9)),
  ((30, 6), (31, 7)), ((32, 6), (31, 6)), ((29, 7), (30, 7)), ((31, 6), (30, 7)), ((32, 7), (31, 8)),
  ((31, 7), (31, 8)), ((30, 7), (31, 8)), ((28, 7), (29, 8)), ((30, 8), (30, 9)), ((29, 8), (30, 9)),
  ((31, 9), (30, 9)), ((31, 8), (30, 9)), ((30, 13), (29, 12)), ((30, 14), (29, 13)), ((27, 13), (28, 12)),
  ((29, 13), (28, 12)), ((28, 14), (28, 13)), ((26, 15), (27, 14)), ((23, 15), (24, 15)), ((24, 14), (25, 14)),
  ((24, 15), (25, 14)), ((25, 13), (26, 13)), ((27, 14), (26, 13)), ((25, 14), (26, 13)), ((25, 11), (25, 10)),
  ((25, 12), (26, 11)), ((25, 10), (26, 11)), ((26, 12), (27, 12)), ((28, 13), (27, 12)), ((26, 11), (27, 12)),
  ((26, 13), (27, 12)), ((25, 9), (26, 10)), ((26, 7), (25, 8)), ((26, 8), (26, 9)), ((25, 8), (26, 9)),
  ((27, 11), (27, 10)), ((26, 10), (27, 10)), ((26, 9), (27, 10)), ((29, 11), (28, 11)), ((29, 12), (28, 11)),
  ((28, 12), (28, 11)), ((27, 10), (28, 11)), ((27, 12), (28, 11)), ((27, 7), (27, 8)), ((27, 9), (28, 9)),
  ((28, 8), (28, 9)), ((27, 8), (28, 9)), ((28, 10), (29, 10)), ((29, 9), (29, 10)), ((30, 10), (29, 10)),
  ((28, 9), (29, 10)), ((30, 11), (29, 10)), ((30, 9), (29, 10)), ((28, 11), (29, 10)), ((32, 32), (32, 31)),
  ((31, 31), (31, 30)), ((32, 31), (31, 30)), ((32, 28), (31, 29)), ((32, 29), (31, 29)), ((32, 30), (31, 29)),
  ((31, 30), (31, 29)), ((32, 27), (31, 28)), ((32, 25), (31, 26)), ((32, 26), (31, 27)), ((31, 26), (31, 27)),
  ((27, 32), (27, 31)), ((31, 32), (30, 32)), ((28, 32), (29, 31)), ((30, 32), (29, 31)), ((28, 31), (28, 30)),
  ((27, 31), (28, 30)), ((29, 31), (28, 30)), ((29, 32), (30, 31)), ((30, 30), (29, 30)), ((30, 31), (29, 30)),
  ((27, 30), (28, 29)), ((30, 29), (29, 29)), ((28, 29), (29, 29)), ((29, 30), (29, 29)), ((28, 30), (29, 29)),
  ((32, 24), (31, 25)), ((30, 25), (30, 26)), ((31, 25), (30, 26)), ((26, 29), (27, 29)), ((26, 26), (26, 27)),
  ((26, 28), (27, 27)), ((26, 27), (27, 27)), ((27, 28), (28, 28)), ((27, 29), (28, 28)), ((27, 27), (28, 28)),
  ((27, 26), (28, 27)), ((31, 24), (30, 24)), ((29, 24), (29, 25)), ((30, 24), (29, 25)), ((27, 24), (28, 25)),
  ((28, 23), (28, 24)), ((27, 22), (27, 23)), ((26, 23), (26, 24)), ((27, 23), (26, 24)), ((26, 25), (27, 25)),
  ((28, 24), (27, 25)), ((26, 24), (27, 25)), ((29, 26), (28, 26)), ((28, 25), (28, 26)), ((29, 25), (28, 26)),
  ((27, 25), (28, 26)), ((29, 28), (29, 27)), ((28, 27), (29, 27)), ((30, 26), (29, 27)), ((28, 28), (29, 27)),
  ((28, 26), (29, 27)), ((30, 27), (30, 28)), ((31, 28), (30, 28)), ((31, 27), (30, 28)), ((31, 29), (30, 28)),
  ((29, 29), (30, 28)), ((29, 27), (30, 28))]

theorem board_33_33 : A 33 33 ≤ 17 :=
  checker_sound (kingLayout 33 33) (moves := moves_33_33) (by decide +kernel)

/-! ## 7. The boundary costs a bounded number of stacks -/

/-- The 8 × 33 board needs exactly 4 stacks, and so on: at(K_{8i,33j}) ≤ 4ij. -/
theorem perfect_boards (i j : ℕ) : A (8 * i) (33 * j) ≤ 4 * (i * j) := A_grid board_8_33 i j

/-- **For all a, b ≥ 224: at(K_{a,b}) ≤ (ab + 3665) / 66, that is less than ab/66 + 56.** -/
theorem bounded_boundary_cost {a b : ℕ} (ha : 224 ≤ a) (hb : 224 ≤ b) :
    66 * acquisition (KRect a b) ≤ a * b + 3665 := by
  obtain ⟨x, j, hj, rfl⟩ : ∃ x j, j ≤ 7 ∧ a = 8 * x + 33 * j :=
    ⟨(a - 33 * (a % 8)) / 8, a % 8, by omega, by omega⟩
  obtain ⟨s, k, hk, hs⟩ : ∃ s k, k ≤ 7 ∧ b = 8 * s + 33 * k :=
    ⟨(b - 33 * (b % 8)) / 8, b % 8, by omega, by omega⟩
  obtain ⟨y, t, ht, hy⟩ : ∃ y t, t ≤ 32 ∧ b = 33 * y + 8 * t :=
    ⟨(b - 8 * (29 * b % 33)) / 33, 29 * b % 33, by omega, by omega⟩
  obtain ⟨z, v, hv, rfl⟩ : ∃ z v, v ≤ 32 ∧ x = 33 * z + v := ⟨x / 33, x % 33, by omega, by omega⟩
  have cut : A (8 * (33 * z + v) + 33 * j) b ≤ A (8 * (33 * z + v)) b + A (33 * j) b := A_rows _ _ _
  have top : A (8 * (33 * z + v)) b ≤ 4 * ((33 * z + v) * y) + (4 * ((8 * z) * t) + 1 * (v * t)) := by
    rw [hy]
    refine (A_cols _ _ _).trans (Nat.add_le_add (perfect_boards _ _) ?_)
    rw [show 8 * (33 * z + v) = 33 * (8 * z) + 8 * v by ring]
    exact (A_rows _ _ _).trans (Nat.add_le_add (A_grid board_33_8 _ _) (A_grid board_8_8 _ _))
  have bottom : A (33 * j) b ≤ 4 * (j * s) + 17 * (j * k) := by
    rw [hs]
    exact (A_cols _ _ _).trans (Nat.add_le_add (A_grid board_33_8 _ _) (A_grid board_33_33 _ _))
  have e1 : (8 * (33 * z + v)) * b = 264 * ((33 * z + v) * y) + 2112 * (z * t) + 64 * (v * t) := by
    rw [hy]; ring
  have e2 : (33 * j) * b = 264 * (j * s) + 1089 * (j * k) := by rw [hs]; ring
  have b1 : v * t ≤ 32 * 32 := Nat.mul_le_mul hv ht
  have b2 : j * k ≤ 7 * 7 := Nat.mul_le_mul hj hk
  have e3 : 8 * z * t = 8 * (z * t) := by ring
  rw [add_mul, e1, e2]
  rw [e3] at top
  change 66 * A _ _ ≤ _
  omega

end Stacking

#print axioms Stacking.bounded_boundary_cost
