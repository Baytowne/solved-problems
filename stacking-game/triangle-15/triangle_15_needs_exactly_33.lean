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


/-! ## 5. Lower bounds on the triangle by weights and a small case tree

A cell `(r, c)` gets the number `40 r + c`; a set of cells is written as a number whose binary digits mark the cells. -/

namespace Stacking
open Finset Function

section Fuse
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- `Built G v S`: the tokens of the cells `S` can be gathered on `v` without using other cells. -/
inductive Built (G : SimpleGraph V) : V → Finset V → Prop
  | one (v : V) : Built G v {v}
  | fuse {u v : V} {S R : Finset V} : Built G v S → Built G u R → G.Adj u v → Disjoint S R →
      R.card ≤ S.card → Built G v (S ∪ R)

/-- At every moment the board is divided into the origins of the stacks, and each part is `Built`. -/
theorem reachable_built {h : V → ℕ} (hr : Reachable G h) : ∃ own : V → Finset V,
    (∀ v, (own v).card = h v) ∧ (∀ v, h v ≠ 0 → Built G v (own v)) ∧
    (∀ u v, u ≠ v → Disjoint (own u) (own v)) ∧ ∀ x, ∃ v, x ∈ own v := by
  induction hr with
  | refl => exact ⟨fun v => {v}, by simp, fun v _ => .one v, fun u v h => by simpa using h,
      fun x => ⟨x, by simp⟩⟩
  | @tail h _ _ m ih =>
    obtain ⟨own, hc, hb, hd, ha⟩ := ih
    obtain ⟨u, v, adj, pos, le, rfl⟩ := m
    have ne := adj.ne
    refine ⟨fun w => if w = u then ∅ else if w = v then own v ∪ own u else own w, ?_, ?_, ?_, ?_⟩
    · intro w
      simp only [shift_apply]
      split_ifs with h1 h2
      · simp
      · rw [card_union_of_disjoint (hd v u ne.symm), hc, hc]
      · exact hc w
    · intro w hw
      simp only [shift_apply] at hw
      beta_reduce
      split_ifs at hw ⊢ with h1 h2
      · exact absurd rfl hw
      · subst h2
        exact .fuse (hb _ (by omega)) (hb u (by omega)) adj (hd _ _ ne.symm) (by rw [hc, hc]; exact le)
      · exact hb w hw
    · intro a b hab
      simp only
      split_ifs with h1 h2 h3 h4 h5 h6 h7
      all_goals first
        | exact disjoint_empty_left _
        | exact disjoint_empty_right _
        | (exact absurd (h1.trans h2.symm) hab)
        | (subst_vars; exact absurd rfl hab)
        | (subst_vars; exact disjoint_union_left.2 ⟨hd _ _ (by tauto), hd _ _ (by tauto)⟩)
        | (subst_vars; exact disjoint_union_right.2 ⟨hd _ _ (by tauto), hd _ _ (by tauto)⟩)
        | exact hd _ _ hab
    · intro x
      obtain ⟨w, hw⟩ := ha x
      by_cases h1 : w = u
      · subst h1; exact ⟨v, by simp [ne.symm, hw]⟩
      · by_cases h2 : w = v
        · subst h2; exact ⟨w, by simp [ne.symm, hw]⟩
        · exact ⟨w, by simp [h1, h2, hw]⟩
end Fuse

/-! ### The list of footprints -/

/-- The number whose binary digits are the members of the list. -/
def mask (l : List ℕ) : ℕ := l.foldr (fun o m => 2 ^ o ||| m) 0

theorem testBit_mask (l : List ℕ) (y : ℕ) : (mask l).testBit y = true ↔ y ∈ l := by
  induction l with
  | nil => simp [mask]
  | cons a l ih =>
    have : mask (a :: l) = 2 ^ a ||| mask l := rfl
    rw [this, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, List.mem_cons, decide_eq_true_eq]
    exact or_congr_left eq_comm

/-- Footprints and the cell where the stack stands:
(which digit that cell is, the set, its size). -/
def rooted : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => [(0, 0x1, 1), (1, 0x3, 2), (0, 0x3, 2), (0, 0x20000000001, 2), (1, 0x7, 3), (1, 0x40000000003, 3), (0, 0x20000000003, 3), (42, 0xe0000000001, 4), (42, 0x800000000060000000001, 4), (40, 0x38000000001, 4), (40, 0x200000000030000000001, 4), (2, 0xf, 4), (2, 0x80000000007, 4), (1, 0xf, 4), (1, 0x40000000007, 4), (1, 0x60000000003, 4), (1, 0xc0000000003, 4), (0, 0x20000000007, 4), (0, 0x30000000003, 4), (0, 0x60000000003, 4), (42, 0x8000000000e0000000001, 5), (40, 0x200000000038000000001, 5), (2, 0x8000000000f, 5), (1, 0x4000000000f, 5), (1, 0x60000000007, 5), (1, 0xc0000000007, 5), (42, 0x8000000000e0000000005, 6), (42, 0x8000000000f0000000001, 6), (42, 0x8000000001e0000000001, 6), (42, 0xc000000000e0000000001, 6), (42, 0x18000000000e0000000001, 6), (40, 0x20000000003c000000001, 6), (40, 0x200000000078000000001, 6), (40, 0x300000000038000000001, 6), (40, 0x600000000038000000001, 6), (2, 0x8000000001f, 6), (2, 0xc000000000f, 6), (2, 0x18000000000f, 6), (1, 0x6000000000f, 6), (1, 0xc000000000f, 6), (1, 0xe0000000007, 6), (42, 0x8000000000f0000000005, 7), (42, 0x8000000001e0000000005, 7), (42, 0x8000000001f0000000001, 7), (42, 0xc000000000f0000000001, 7), (42, 0x18000000000f0000000001, 7), (42, 0x1c000000000e0000000001, 7), (40, 0x20000000007c000000001, 7), (40, 0x300000000078000000001, 7), (40, 0x600000000078000000001, 7), (40, 0x700000000038000000001, 7), (2, 0x1c000000000f, 7), (1, 0xe000000000f, 7), (43, 0x10000000001e000000000b, 8), (43, 0x10000000003e0000000003, 8), (43, 0x18000000001e0000000003, 8), (43, 0x30000000001e0000000003, 8), (42, 0x8000000000f0000000007, 8), (42, 0x8000000001e0000000007, 8), (42, 0x8000000001f0000000003, 8), (42, 0xc000000000f0000000003, 8), (42, 0x18000000000f0000000003, 8), (42, 0x8000000001e000000000d, 8), (42, 0x8000000000f8000000005, 8), (42, 0xa000000000f0000000005, 8), (42, 0x8000000003e0000000005, 8), (42, 0x28000000001e0000000005, 8), (42, 0x8000000001f8000000001, 8), (42, 0xc000000000f8000000001, 8), (42, 0x18000000000f8000000001, 8), (42, 0xa000000001f0000000001, 8), (42, 0xe000000000f0000000001, 8), (42, 0x1a000000000f0000000001, 8), (42, 0x1e000000000e0000000001, 8), (42, 0x3c000000000e0000000001, 8), (42, 0x8000000001c000000000e0000000001, 8), (42, 0x20000000001c000000000e0000000001, 8), (41, 0x4000000000f8000000003, 8), (41, 0x6000000000f0000000003, 8), (41, 0xc000000000f0000000003, 8), (40, 0x20000000007c000000003, 8), (40, 0x300000000078000000003, 8), (40, 0x600000000078000000003, 8), (40, 0x2000000000fc000000001, 8), (40, 0xa0000000007c000000001, 8), (40, 0x3000000000f8000000001, 8), (40, 0x6000000000f8000000001, 8), (40, 0xb00000000078000000001, 8), (40, 0xe00000000078000000001, 8), (40, 0x780000000038000000001, 8), (40, 0xf00000000038000000001, 8), (40, 0x2000000000700000000038000000001, 8), (40, 0x8000000000700000000038000000001, 8), (2, 0x1e000000000f, 8), (2, 0x3c000000000f, 8), (2, 0x8000000001c000000000f, 8), (2, 0x20000000001c000000000f, 8), (1, 0xf000000000f, 8), (1, 0x1e000000000f, 8), (1, 0x4000000000e000000000f, 8), (1, 0x10000000000e000000000f, 8)]
  | _ => [(0, 0x1, 1), (41, 0x20000000001, 2), (1, 0x3, 2), (0, 0x3, 2), (41, 0x30000000001, 3), (41, 0x60000000001, 3), (1, 0x7, 3), (42, 0x60000000003, 4), (42, 0xc0000000003, 4), (41, 0x30000000003, 4), (41, 0x60000000003, 4), (41, 0x38000000001, 4), (41, 0x70000000001, 4), (41, 0x200000000030000000001, 4), (41, 0xe0000000001, 4), (41, 0x800000000060000000001, 4), (2, 0xf, 4), (1, 0xf, 4), (1, 0x20000000007, 4), (1, 0x80000000007, 4), (42, 0xe0000000003, 5), (41, 0x70000000003, 5), (41, 0x78000000001, 5), (41, 0xf0000000001, 5), (41, 0x200000000070000000001, 5), (41, 0x800000000070000000001, 5), (42, 0xe0000000007, 6), (42, 0xf0000000003, 6), (42, 0x1e0000000003, 6), (42, 0x4000000000e0000000003, 6), (42, 0x10000000000e0000000003, 6), (41, 0x78000000003, 6), (41, 0xf0000000003, 6), (41, 0x200000000070000000003, 6), (41, 0x800000000070000000003, 6), (41, 0xf8000000001, 6), (41, 0x200000000078000000001, 6), (41, 0x800000000078000000001, 6), (41, 0x2000000000f0000000001, 6), (41, 0x8000000000f0000000001, 6), (41, 0xa00000000070000000001, 6), (42, 0xf0000000007, 7), (42, 0x1e0000000007, 7), (42, 0x4000000000e0000000007, 7), (42, 0x10000000000e0000000007, 7), (42, 0x4000000000f0000000003, 7), (42, 0x10000000001e0000000003, 7), (41, 0x200000000078000000003, 7), (41, 0x8000000000f0000000003, 7), (41, 0x2000000000f8000000001, 7), (41, 0x8000000000f8000000001, 7), (41, 0xa00000000078000000001, 7), (41, 0xa000000000f0000000001, 7), (83, 0x1e000000000e0000000001, 8), (83, 0x3c000000000e0000000001, 8), (83, 0x8000000001c000000000e0000000001, 8), (83, 0x20000000001c000000000e0000000001, 8), (81, 0x780000000038000000001, 8), (81, 0xf00000000038000000001, 8), (81, 0x2000000000700000000038000000001, 8), (81, 0x8000000000700000000038000000001, 8), (43, 0x1e000000000f, 8), (43, 0x3c000000000f, 8), (43, 0x8000000001c000000000f, 8), (43, 0x20000000001c000000000f, 8), (43, 0x8000000001e0000000007, 8), (43, 0x8000000001e000000000d, 8), (43, 0x8000000003e0000000005, 8), (43, 0x28000000001e0000000005, 8), (42, 0xf000000000f, 8), (42, 0x1e000000000f, 8), (42, 0x4000000000e000000000f, 8), (42, 0x10000000000e000000000f, 8), (42, 0x10000000001e000000000b, 8), (42, 0x4000000000f8000000003, 8), (42, 0x6000000000f0000000003, 8), (42, 0xc000000000f0000000003, 8), (42, 0x10000000003e0000000003, 8), (42, 0x18000000001e0000000003, 8), (42, 0x30000000001e0000000003, 8), (41, 0x8000000000f0000000007, 8), (41, 0x20000000007c000000003, 8), (41, 0x300000000078000000003, 8), (41, 0x600000000078000000003, 8), (41, 0x8000000001f0000000003, 8), (41, 0xc000000000f0000000003, 8), (41, 0x18000000000f0000000003, 8), (41, 0x8000000000f8000000005, 8), (41, 0xa000000000f0000000005, 8), (41, 0x2000000000fc000000001, 8), (41, 0xa0000000007c000000001, 8), (41, 0x8000000001f8000000001, 8), (41, 0x3000000000f8000000001, 8), (41, 0x6000000000f8000000001, 8), (41, 0xc000000000f8000000001, 8), (41, 0x18000000000f8000000001, 8), (41, 0xb00000000078000000001, 8), (41, 0xe00000000078000000001, 8), (41, 0xa000000001f0000000001, 8), (41, 0xe000000000f0000000001, 8), (41, 0x1a000000000f0000000001, 8)]
/-- Footprints whose first cell is an upward (0) or downward (1) cell, relative to it. -/
def shapes : ℕ → List (List ℕ)
  | 0 => [[0, 1, 2, 3, 41, 42, 43, 44], [0, 1, 2, 3, 42, 43, 44, 45], [0, 1, 2, 3, 42, 43, 44, 83], [0, 1, 2, 3, 42, 43, 44, 85], [0, 1, 2, 40, 41, 42, 43, 83], [0, 1, 2, 41, 42, 43, 44, 83], [0, 1, 38, 39, 40, 41, 42, 81], [0, 1, 39, 40, 41, 42, 80, 81], [0, 1, 39, 40, 41, 42, 81, 82], [0, 1, 40, 41, 42, 43, 44, 83], [0, 1, 40, 41, 42, 43, 82, 83], [0, 1, 40, 41, 42, 43, 83, 84], [0, 2, 3, 41, 42, 43, 44, 83], [0, 2, 39, 40, 41, 42, 43, 83], [0, 2, 40, 41, 42, 43, 81, 83], [0, 2, 41, 42, 43, 44, 45, 83], [0, 2, 41, 42, 43, 44, 83, 85], [0, 38, 39, 40, 41, 42, 43, 81], [0, 38, 39, 40, 41, 42, 81, 83], [0, 39, 40, 41, 42, 43, 44, 83], [0, 39, 40, 41, 42, 43, 80, 81], [0, 39, 40, 41, 42, 43, 81, 82], [0, 39, 40, 41, 42, 43, 82, 83], [0, 39, 40, 41, 42, 43, 83, 84], [0, 39, 40, 41, 42, 80, 81, 83], [0, 39, 40, 41, 42, 81, 82, 83], [0, 39, 40, 41, 79, 80, 81, 82], [0, 39, 40, 41, 80, 81, 82, 83], [0, 39, 40, 41, 80, 81, 82, 121], [0, 39, 40, 41, 80, 81, 82, 123], [0, 40, 41, 42, 43, 44, 81, 83], [0, 40, 41, 42, 43, 81, 82, 83], [0, 40, 41, 42, 43, 81, 83, 84], [0, 41, 42, 43, 81, 82, 83, 84], [0, 41, 42, 43, 82, 83, 84, 85], [0, 41, 42, 43, 82, 83, 84, 123], [0, 41, 42, 43, 82, 83, 84, 125], [0, 1, 2, 3, 42, 43, 44], [0, 1, 39, 40, 41, 42, 81], [0, 1, 40, 41, 42, 43, 83], [0, 2, 40, 41, 42, 43, 83], [0, 2, 41, 42, 43, 44, 83], [0, 38, 39, 40, 41, 42, 81], [0, 39, 40, 41, 42, 43, 81], [0, 39, 40, 41, 42, 43, 83], [0, 39, 40, 41, 42, 80, 81], [0, 39, 40, 41, 42, 81, 82], [0, 39, 40, 41, 42, 81, 83], [0, 39, 40, 41, 80, 81, 82], [0, 40, 41, 42, 43, 44, 83], [0, 40, 41, 42, 43, 81, 83], [0, 40, 41, 42, 43, 82, 83], [0, 40, 41, 42, 43, 83, 84], [0, 41, 42, 43, 82, 83, 84], [0, 1, 2, 3, 4, 43], [0, 1, 2, 3, 42, 43], [0, 1, 2, 3, 43, 44], [0, 1, 39, 40, 41, 42], [0, 1, 40, 41, 42, 43], [0, 1, 40, 41, 42, 81], [0, 1, 40, 41, 42, 83], [0, 2, 41, 42, 43, 83], [0, 38, 39, 40, 41, 81], [0, 39, 40, 41, 42, 43], [0, 39, 40, 41, 42, 81], [0, 39, 40, 41, 42, 83], [0, 39, 40, 41, 80, 81], [0, 39, 40, 41, 81, 82], [0, 40, 41, 42, 43, 81], [0, 40, 41, 42, 43, 83], [0, 40, 41, 42, 81, 83], [0, 41, 42, 43, 44, 83], [0, 41, 42, 43, 82, 83], [0, 41, 42, 43, 83, 84], [0, 1, 2, 3, 43], [0, 1, 40, 41, 42], [0, 39, 40, 41, 42], [0, 39, 40, 41, 81], [0, 40, 41, 42, 43], [0, 40, 41, 42, 81], [0, 40, 41, 42, 83], [0, 41, 42, 43, 83], [0, 1, 2, 3], [0, 1, 2, 41], [0, 1, 2, 43], [0, 1, 40, 41], [0, 1, 41, 42], [0, 39, 40, 41], [0, 40, 41, 42], [0, 40, 41, 81], [0, 41, 42, 43], [0, 41, 42, 83], [0, 1, 2], [0, 1, 41], [0, 40, 41], [0, 41, 42], [0, 1], [0, 41], [0]]
  | _ => [[0, 1, 2, 3, 40, 41, 42, 43], [0, 1, 2, 3, 41, 42, 43, 44], [0, 1, 2, 3, 41, 42, 43, 82], [0, 1, 2, 3, 41, 42, 43, 84], [0, 1, 3, 41, 42, 43, 44, 84], [0, 1, 39, 40, 41, 42, 43, 82], [0, 1, 40, 41, 42, 43, 81, 82], [0, 1, 40, 41, 42, 43, 82, 83], [0, 1, 41, 42, 43, 44, 45, 84], [0, 1, 41, 42, 43, 44, 83, 84], [0, 1, 41, 42, 43, 44, 84, 85], [0, 1, 2, 3, 41, 42, 43], [0, 1, 2, 40, 41, 42, 43], [0, 1, 2, 41, 42, 43, 44], [0, 1, 2, 41, 42, 43, 82], [0, 1, 2, 41, 42, 43, 84], [0, 1, 40, 41, 42, 43, 82], [0, 1, 41, 42, 43, 44, 84], [0, 1, 2, 3, 41, 42], [0, 1, 2, 3, 42, 43], [0, 1, 2, 41, 42, 43], [0, 1, 40, 41, 42, 43], [0, 1, 41, 42, 43, 44], [0, 1, 41, 42, 43, 82], [0, 1, 41, 42, 43, 84], [0, 1, 2, 3, 42], [0, 1, 2, 41, 42], [0, 1, 2, 42, 43], [0, 1, 41, 42, 43], [0, 1, 2, 3], [0, 1, 2, 42], [0, 1, 41, 42], [0, 1, 42, 43], [0, 1, 2], [0, 1, 42], [0, 1], [0]]


/-- `f n`, computing `n` first. -/
def force {α : Type} (n : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun m _ => f (m + 1)) n
theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by cases n <;> rfl

theorem raw_land (a b : ℕ) : Nat.land a b = a &&& b := rfl
theorem raw_lor (a b : ℕ) : Nat.lor a b = a ||| b := rfl
theorem raw_xor (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem raw_shl (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
theorem raw_shr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
theorem raw_add (a b : ℕ) : Nat.add a b = a + b := rfl
theorem raw_sub (a b : ℕ) : Nat.sub a b = a - b := rfl

/-- The three neighbours `u` of an upward (0) or downward (1) cell `v`, as pairs `(up, dn)`:
the numbers of the cells satisfy `u + dn = v + up`. -/
def dirs : ℕ → List (ℕ × ℕ)
  | 0 => [(0, 1), (1, 0), (41, 0)]
  | _ => [(0, 1), (1, 0), (0, 41)]

/-- The rooted list contains the single cell and is closed under legal merges. Two sets with
different first cells are first moved to a common first cell. -/
def closedCheck : Bool :=
  [0, 1].all fun e =>
    (rooted e).any (fun p => Nat.beq p.1 0 && Nat.beq p.2.1 1 && Nat.beq p.2.2 1) &&
    (rooted (1 - e)).all fun q => (dirs e).all fun d => force (Nat.add q.1 d.2) fun b =>
      (rooted e).all fun p => !Nat.ble q.2.2 p.2.2 ||
        force (Nat.add p.1 d.1) fun a =>
        force (Nat.shiftLeft p.2.1 (Nat.sub b a)) fun p' =>
        force (Nat.shiftLeft q.2.1 (Nat.sub a b)) fun q' => !Nat.beq (Nat.land p' q') 0 ||
          force (Nat.lor p' q') fun x => force (Nat.add p.1 (Nat.sub b a)) fun t =>
          force (Nat.add p.2.2 q.2.2) fun y =>
          (rooted e).any fun z => Nat.beq z.2.2 y && Nat.beq z.1 t && Nat.beq z.2.1 x

/-- Every rooted footprint is a listed shape, and shapes start at 0. -/
def shapeCheck : Bool :=
  ([0, 1].all fun e => (rooted e).all fun p =>
    (shapes ((e + p.1) % 2)).any fun s => Nat.beq (mask s) p.2.1) &&
  [0, 1].all fun e => (shapes e).all fun s => s.head? == some 0 && decide s.Nodup

theorem closed_ok : closedCheck = true := by decide +kernel
theorem shape_ok : shapeCheck = true := by decide +kernel

def sl {n : ℕ} (v : TriCell n) : ℕ := 40 * v.1.val + v.2.val

theorem sl_injective {n : ℕ} (hn : n ≤ 20) : Injective (sl (n := n)) := by
  intro a b h
  apply triName_injective
  have := a.1.2; have := b.1.2; have := a.2.2; have := b.2.2
  simp only [sl] at h
  simp only [triName, Prod.mk.injEq]
  omega

theorem adj_dir {n : ℕ} {u v : TriCell n} (h : (T n).Adj u v) :
    sl u % 2 = 1 - sl v % 2 ∧ ∃ d ∈ dirs (sl v % 2), sl u + d.2 = sl v + d.1 := by
  obtain ⟨-, h⟩ := h
  simp only [triStep, triName] at h
  have e : ∀ w : TriCell n, sl w % 2 = w.2.val % 2 := fun w => by simp only [sl]; omega
  rcases Nat.mod_two_eq_zero_or_one (sl v) with hv | hv <;> rw [hv] <;>
    have hv' := hv <;> rw [e] at hv'
  · refine ⟨by rw [e]; omega, ?_⟩
    simp only [dirs, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    simp only [sl]; omega
  · refine ⟨by rw [e]; omega, ?_⟩
    simp only [dirs, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    simp only [sl]; omega

/-- The number `p` describes the set `S`; the cell `v` is its digit `t`. -/
def Fits {n : ℕ} (v : TriCell n) (S : Finset (TriCell n)) (t p : ℕ) : Prop :=
  (∀ x ∈ S, ∃ y, p.testBit y = true ∧ sl x + t = y + sl v) ∧
  ∀ y, p.testBit y = true → ∃ x ∈ S, sl x + t = y + sl v

theorem Fits.shift {n : ℕ} {u v : TriCell n} {S : Finset (TriCell n)} {t p : ℕ} (F : Fits u S t p)
    {t' k : ℕ} (h : t + k + sl v = t' + sl u) : Fits v S t' (p <<< k) := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨y, hy, e⟩ := F.1 x hx
    refine ⟨y + k, ?_, by omega⟩
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, by rwa [Nat.add_sub_cancel]⟩
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hy
    obtain ⟨x, hx, e⟩ := F.2 _ hy.2
    exact ⟨x, hx, by have := hy.1; omega⟩

theorem built_listed {n : ℕ} (hn : n ≤ 20) {v : TriCell n} {S : Finset (TriCell n)}
    (h : Built (T n) v S) : ∃ p ∈ rooted (sl v % 2), p.2.2 = S.card ∧ Fits v S p.1 p.2.1 := by
  have C := closed_ok
  simp only [closedCheck, force_eq, raw_land, raw_lor, raw_add, raw_shl, raw_sub, List.all_eq_true,
    Bool.and_eq_true, List.any_eq_true, Nat.beq_eq] at C
  have two : ∀ w : TriCell n, sl w % 2 ∈ [0, 1] := fun w => by simp; omega
  induction h with
  | one v =>
    obtain ⟨p, hp, ⟨h0, h1⟩, h2⟩ := (C _ (two v)).1
    refine ⟨p, hp, by simp [h2], ?_, ?_⟩
    · intro x hx
      obtain rfl := mem_singleton.1 hx
      exact ⟨0, by rw [h1]; rfl, by omega⟩
    · intro y hy
      rw [h1, show 1 = 2 ^ 0 from rfl, Nat.testBit_two_pow, decide_eq_true_eq] at hy
      exact ⟨v, by simp, by omega⟩
  | @fuse u v S R _ _ adj dis le ihS ihR =>
    obtain ⟨p, hp, pc, pF⟩ := ihS
    obtain ⟨q, hq, qc, qF⟩ := ihR
    obtain ⟨par, d, hd, hdir⟩ := adj_dir adj
    rw [par] at hq
    have c2 := (C _ (two v)).2 q hq d hd p hp
    have P := pF.shift (v := v) (t' := p.1 + (q.1 + d.2 - (p.1 + d.1)))
      (k := q.1 + d.2 - (p.1 + d.1)) rfl
    have F := qF.shift (v := v) (t' := p.1 + (q.1 + d.2 - (p.1 + d.1)))
      (k := p.1 + d.1 - (q.1 + d.2)) (by omega)
    generalize p.2.1 <<< (q.1 + d.2 - (p.1 + d.1)) = p' at c2 P
    generalize q.2.1 <<< (p.1 + d.1 - (q.1 + d.2)) = q' at c2 F
    have zero : p' &&& q' = 0 := by
      apply Nat.eq_of_testBit_eq
      intro y
      rw [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff]
      by_contra hc
      simp only [not_or, Bool.not_eq_false] at hc
      obtain ⟨x, hx, e⟩ := P.2 y hc.1
      obtain ⟨x', hx', e'⟩ := F.2 y hc.2
      have : x = x' := sl_injective hn (by omega)
      subst this
      exact disjoint_left.1 dis hx hx'
    rw [zero, pc, qc, Nat.ble_eq_true_of_le le] at c2
    simp only [Bool.not_true, Bool.false_or, Nat.beq_refl, List.any_eq_true, Bool.and_eq_true,
      Nat.beq_eq] at c2
    obtain ⟨z, hz, ⟨z2, z0⟩, z1⟩ := c2
    refine ⟨z, hz, by rw [z2, card_union_of_disjoint dis], fun x hx => ?_, fun y hy => ?_⟩
    · rcases mem_union.1 hx with hx | hx
      · obtain ⟨y, hy, e⟩ := P.1 x hx
        exact ⟨y, by rw [z1, Nat.testBit_or, hy, Bool.true_or], by rw [z0]; exact e⟩
      · obtain ⟨y, hy, e⟩ := F.1 x hx
        exact ⟨y, by rw [z1, Nat.testBit_or, hy, Bool.or_true], by rw [z0]; exact e⟩
    · rw [z1, Nat.testBit_or, Bool.or_eq_true] at hy
      rw [z0]
      rcases hy with hy | hy
      · obtain ⟨x, hx, e⟩ := P.2 y hy; exact ⟨x, mem_union_left _ hx, e⟩
      · obtain ⟨x, hx, e⟩ := F.2 y hy; exact ⟨x, mem_union_right _ hx, e⟩

/-- A set of cell numbers that is a listed shape with least member `i`. -/
def Piece (S : Finset ℕ) : Prop := ∃ i, ∃ s ∈ shapes (i % 2), S = (s.map (i + ·)).toFinset

theorem shape_facts {e : ℕ} (he : e ∈ [0, 1]) {s : List ℕ} (hs : s ∈ shapes e) :
    0 ∈ s ∧ s.Nodup := by
  have C := shape_ok
  simp only [shapeCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at C
  obtain ⟨h0, h1⟩ := C.2 e he s hs
  exact ⟨by cases s <;> simp_all, h1⟩

theorem mod_mem (i : ℕ) : i % 2 ∈ [0, 1] := by simp; omega

theorem built_piece {n : ℕ} (hn : n ≤ 20) {v : TriCell n} {S : Finset (TriCell n)}
    (h : Built (T n) v S) : Piece (S.image sl) := by
  obtain ⟨p, hp, -, F1, F2⟩ := built_listed hn h
  have C := shape_ok
  simp only [shapeCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Nat.beq_eq] at C
  obtain ⟨s, hs, e⟩ := C.1 _ (mod_mem _) p hp
  have z := (shape_facts (mod_mem _) hs).1
  rw [← e] at F1 F2
  obtain ⟨x0, -, e0⟩ := F2 0 ((testBit_mask _ _).2 z)
  refine ⟨sl v - p.1, s, ?_, ?_⟩
  · rwa [show (sl v - p.1) % 2 = (sl v % 2 + p.1) % 2 by omega]
  · ext y
    simp only [mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, e'⟩ := F1 x hx
      exact ⟨y, (testBit_mask _ _).1 hy, by omega⟩
    · rintro ⟨o, ho, rfl⟩
      obtain ⟨x, hx, e'⟩ := F2 o ((testBit_mask _ _).2 ho)
      exact ⟨x, hx, by omega⟩

/-- `F` can be divided into `m` pieces. -/
inductive Tiled : Finset ℕ → ℕ → Prop
  | nil : Tiled ∅ 0
  | cons {S F : Finset ℕ} {m : ℕ} : Piece S → Disjoint S F → Tiled F m → Tiled (S ∪ F) (m + 1)

theorem Tiled.pick {F : Finset ℕ} {m : ℕ} (h : Tiled F m) {i : ℕ} (hi : i ∈ F) :
    ∃ S F' m', Piece S ∧ i ∈ S ∧ Disjoint S F' ∧ F = S ∪ F' ∧ m = m' + 1 ∧ Tiled F' m' := by
  induction h with
  | nil => simp at hi
  | @cons S F m hS hd hF ih =>
    by_cases his : i ∈ S
    · exact ⟨S, F, m, hS, his, hd, rfl, rfl, hF⟩
    · obtain ⟨S', F', m', h1, h2, h3, rfl, rfl, h6⟩ := ih ((mem_union.1 hi).resolve_left his)
      rw [disjoint_union_right] at hd
      refine ⟨S', S ∪ F', m' + 1, h1, h2, disjoint_union_right.2 ⟨hd.1.symm, h3⟩, ?_, rfl,
        .cons hS hd.2 h6⟩
      ext x; simp only [mem_union]; tauto

theorem reachable_tiled {n : ℕ} (hn : n ≤ 20) {h : TriCell n → ℕ} (hr : Reachable (T n) h) :
    Tiled (univ.image (sl (n := n))) (numStacks h) := by
  obtain ⟨own, hc, hb, hd, ha⟩ := reachable_built hr
  have key : ∀ A : Finset (TriCell n), (∀ v ∈ A, h v ≠ 0) →
      Tiled ((A.biUnion own).image sl) A.card := by
    intro A
    induction A using Finset.induction_on with
    | empty => intro _; simpa using Tiled.nil
    | @insert v A hv ih =>
      intro hA
      rw [card_insert_of_notMem hv, biUnion_insert, image_union]
      refine .cons (built_piece hn (hb v (hA v (by simp)))) ?_
        (ih fun w hw => hA w (mem_insert_of_mem hw))
      rw [disjoint_image (sl_injective hn), disjoint_biUnion_right]
      exact fun w hw => hd v w (by rintro rfl; exact hv hw)
  have := key (univ.filter fun v => h v ≠ 0) (by simp)
  have e : univ.image (sl (n := n)) = ((univ.filter fun v => h v ≠ 0).biUnion own).image sl := by
    congr 1
    ext x
    simp only [mem_univ, mem_biUnion, mem_filter, true_and, true_iff]
    obtain ⟨v, hv⟩ := ha x
    exact ⟨v, by rw [← hc]; exact card_ne_zero_of_mem hv, hv⟩
  rw [e]
  exact this

/-! ### Many weightings in one number -/

/-- Lane `l` of a number: 48 binary digits. -/
def lane (l X : ℕ) : ℕ := X / (2 ^ 48) ^ l % 2 ^ 48

theorem lane_add {X Y : ℕ} (h : ∀ l, lane l X + lane l Y < 2 ^ 48) (l : ℕ) :
    lane l (X + Y) = lane l X + lane l Y := by
  have low : ∀ l, X % (2 ^ 48) ^ l + Y % (2 ^ 48) ^ l < (2 ^ 48) ^ l := by
    intro l
    induction l with
    | zero => simp [Nat.mod_one]
    | succ l ih =>
      have hl := h l
      unfold lane at hl
      rw [pow_succ, Nat.mod_mul, Nat.mod_mul]
      calc _ = (X % (2 ^ 48) ^ l + Y % (2 ^ 48) ^ l) + (2 ^ 48) ^ l *
              (X / (2 ^ 48) ^ l % 2 ^ 48 + Y / (2 ^ 48) ^ l % 2 ^ 48) := by ring
        _ < (2 ^ 48) ^ l + (2 ^ 48) ^ l *
              (X / (2 ^ 48) ^ l % 2 ^ 48 + Y / (2 ^ 48) ^ l % 2 ^ 48) := by omega
        _ = (2 ^ 48) ^ l * (X / (2 ^ 48) ^ l % 2 ^ 48 + Y / (2 ^ 48) ^ l % 2 ^ 48 + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hl
  have hl := h l
  unfold lane at hl ⊢
  rw [Nat.add_div_eq_of_add_mod_lt (low l), Nat.add_mod, Nat.mod_eq_of_lt hl]

theorem lane_zero (l : ℕ) : lane l 0 = 0 := by simp [lane]

/-- The data of a proof: `K` stacks are to be excluded, a footprint may weigh at most `D`,
there are `L` weightings; `tab` packs the table of (`D` minus weight), cell by cell. -/
structure Cert where
  n : ℕ
  K : ℕ
  D : ℕ
  L : ℕ
  tab : ℕ

namespace Cert
variable (C : Cert)

def cells : List ℕ := (List.range C.n).flatMap fun r => (List.range (2 * r + 1)).map (40 * r + ·)
def at_ (x : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight C.tab (Nat.mul (Nat.mul 48 C.L) x)) (Nat.pow 2 (Nat.mul 48 C.L))
def total : List ℕ → ℕ
  | [] => 0
  | x :: l => Nat.add (C.at_ x) (total l)

/-- No carries: every lane of every entry is small. -/
def cleanCheck : Bool := C.cells.all fun x => (List.range C.L).all fun l =>
  Nat.blt (lane l (C.at_ x)) (2 ^ 38)

/-- Every one of the first lanes of `t` is at least `need - add`. -/
def okLanes (need add : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | l + 1, t => Nat.ble need (Nat.add (Nat.mod t 281474976710656) add) &&
      force (Nat.div t 281474976710656) (okLanes need add l)

/-- In one of the first lanes, `a + tot < b + Y`. -/
def someLane (a b : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | l + 1, t, Y => Nat.blt (Nat.add (Nat.mod t 281474976710656) a) (Nat.add (Nat.mod Y 281474976710656) b) ||
      force (Nat.div t 281474976710656) fun t' => force (Nat.div Y 281474976710656) fun Y' => someLane a b l t' Y'

theorem lane_head (t : ℕ) : lane 0 t = Nat.mod t 281474976710656 := by
  show t / _ ^ 0 % _ = t % _; norm_num
theorem lane_tail (l t : ℕ) : lane l (Nat.div t 281474976710656) = lane (l + 1) t := by
  have e : (2 ^ 48) ^ (l + 1) = 281474976710656 * (2 ^ 48) ^ l := by
    rw [pow_succ, mul_comm]; norm_num
  unfold lane
  rw [e, ← Nat.div_div_eq_div_mul]
  rfl

theorem okLanes_iff (need add : ℕ) : ∀ L t, okLanes need add L t = true →
    ∀ l < L, need ≤ lane l t + add
  | 0, _, _, l, hl => absurd hl (by omega)
  | L + 1, t, h, l, hl => by
    simp only [okLanes, force_eq, Bool.and_eq_true, Nat.ble_eq] at h
    cases l with
    | zero => rw [lane_head]; exact h.1
    | succ l => rw [← lane_tail]; exact okLanes_iff need add L _ h.2 l (by omega)

theorem someLane_iff (a b : ℕ) : ∀ L t Y, someLane a b L t Y = true →
    ∃ l < L, lane l t + a < lane l Y + b
  | 0, _, _, h => by simp [someLane] at h
  | L + 1, t, Y, h => by
    simp only [someLane, force_eq, Bool.or_eq_true, Nat.blt_eq] at h
    rcases h with h | h
    · exact ⟨0, by omega, by rw [lane_head, lane_head]; exact h⟩
    · obtain ⟨l, hl, h⟩ := someLane_iff a b L _ _ h
      exact ⟨l + 1, by omega, by rw [← lane_tail, ← lane_tail]; exact h⟩

/-- Every footprint on the board weighs at most `D` in every weighting. -/
def validCheck : Bool := force (mask C.cells) fun b => C.cells.all fun i => (shapes (i % 2)).all fun s =>
  !Nat.beq (Nat.land (Nat.shiftRight b i) (mask s)) (mask s) ||
    force (C.total (s.map (Nat.add i))) fun t => force (Nat.mul s.length C.D) fun d =>
      okLanes d C.D C.L t

/-- With `k` stacks used, `c` cells left and table sum `Y` over the covered cells, some weighting
shows that more than `K` stacks are needed. -/
def dead (tot k c Y : ℕ) : Bool := 
  force (Nat.mul C.K C.D) fun a => force (Nat.mul (Nat.add c k) C.D) fun b => someLane a b C.L tot Y

/-- The case tree: always cover the first free cell, in every possible way.
Digit `x` of `U` tells whether cell `i + x` is free. -/
def search (tot : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | f + 1, i, U, k, c, Y =>
    bif Nat.beq (Nat.mod U 2) 1 then
      (shapes (i % 2)).all fun s =>
        !Nat.beq (Nat.land U (mask s)) (mask s) ||
        force (Nat.add Y (C.total (s.map (Nat.add i)))) fun Y' =>
          force (Nat.sub c s.length) fun c' =>
          C.dead tot (k + 1) c' Y' ||
          force (Nat.div (Nat.xor U (mask s)) 2) fun U' => search tot f (i + 1) U' (k + 1) c' Y'
    else force (Nat.div U 2) fun U' => search tot f (i + 1) U' k c Y

def check : Bool := C.cleanCheck && C.validCheck && Nat.ble C.n 16 &&
  force (C.total C.cells) fun tot => force (mask C.cells) fun b =>
    C.search tot 700 0 b 0 C.cells.length 0

/-- Sum of lane `l` over a set of cells. -/
def asum (l : ℕ) (F : Finset ℕ) : ℕ := ∑ x ∈ F, lane l (C.at_ x)

variable {C}

theorem lane_big (l x : ℕ) (h : C.L ≤ l) : lane l (C.at_ x) = 0 := by
  have h1 : C.at_ x < 2 ^ (48 * C.L) := Nat.mod_lt _ (show 0 < 2 ^ (48 * C.L) by positivity)
  have h2 : 2 ^ (48 * C.L) ≤ (2 ^ 48) ^ l := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [lane, Nat.div_eq_of_lt (h1.trans_le h2), Nat.zero_mod]

theorem lane_small (h : C.cleanCheck = true) {x : ℕ} (hx : x ∈ C.cells) (l : ℕ) :
    lane l (C.at_ x) < 2 ^ 38 := by
  by_cases hl : l < C.L
  · simp only [cleanCheck, List.all_eq_true, Nat.blt_eq] at h
    exact h x hx l (List.mem_range.2 hl)
  · rw [lane_big l x (by omega)]; norm_num

theorem total_lane (h : C.cleanCheck = true) (l : List ℕ) (hl : ∀ x ∈ l, x ∈ C.cells)
    (hd : l.Nodup) (len : l.length ≤ 300) (j : ℕ) :
    lane j (C.total l) = C.asum j l.toFinset ∧ lane j (C.total l) ≤ l.length * 2 ^ 38 := by
  induction l generalizing j with
  | nil => simp [total, lane_zero, asum]
  | cons x l ih =>
    have len' : l.length ≤ 300 := by simp at len; omega
    have ih := ih (fun y hy => hl y (by simp [hy])) (List.nodup_cons.1 hd).2 len'
    have sm := lane_small h (hl x (by simp))
    have e : lane j (C.total (x :: l)) = lane j (C.at_ x) + lane j (C.total l) := by
      refine lane_add (fun i => ?_) j
      have := (ih i).2; have := sm i
      have : l.length * 2 ^ 38 ≤ 300 * 2 ^ 38 := Nat.mul_le_mul_right _ len'
      omega
    refine ⟨?_, ?_⟩
    · rw [e, (ih j).1, asum, asum, List.toFinset_cons, sum_insert (by simpa using (List.nodup_cons.1 hd).1)]
    · rw [e, List.length_cons, add_mul]
      have := (ih j).2; have := sm j; omega

theorem mem_cells {x : ℕ} : x ∈ C.cells ↔ ∃ r < C.n, ∃ c < 2 * r + 1, 40 * r + c = x := by
  simp [cells]

theorem and_eq_iff {U m : ℕ} : U &&& m = m ↔ ∀ y, m.testBit y = true → U.testBit y = true := by
  constructor
  · intro h y hy
    rw [← h, Nat.testBit_and, Bool.and_eq_true] at hy
    exact hy.1
  · intro h
    apply Nat.eq_of_testBit_eq
    intro y
    rw [Nat.testBit_and]
    cases hy : m.testBit y
    · simp
    · simp [h y hy]

theorem testBit_shape (s : List ℕ) (i y : ℕ) :
    y ∈ (s.map (i + ·)).toFinset ↔ i ≤ y ∧ (mask s).testBit (y - i) = true := by
  rw [testBit_mask, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨o, ho, rfl⟩; exact ⟨by omega, by rwa [Nat.add_sub_cancel_left]⟩
  · rintro ⟨h1, h2⟩; exact ⟨y - i, h2, by omega⟩

theorem half_testBit (U y : ℕ) : (Nat.div U 2).testBit y = U.testBit (y + 1) :=
  (Nat.testBit_succ U y).symm

theorem shape_card {i : ℕ} {s : List ℕ} (hs : s ∈ shapes (i % 2)) :
    (s.map (i + ·)).Nodup ∧ #(s.map (i + ·)).toFinset = s.length := by
  have nd : (s.map (i + ·)).Nodup :=
    (shape_facts (mod_mem i) hs).2.map (fun a b h => by simpa using h)
  exact ⟨nd, by rw [List.toFinset_card_of_nodup nd, List.length_map]⟩

theorem raw_map (i : ℕ) (s : List ℕ) : s.map (Nat.add i) = s.map (i + ·) := rfl
theorem raw_mul (a b : ℕ) : Nat.mul a b = a * b := rfl

theorem piece_weight (h : C.cleanCheck = true) (hv : C.validCheck = true) {S : Finset ℕ}
    (hS : Piece S) (sub : ∀ x ∈ S, x ∈ C.cells) {l : ℕ} (hl : l < C.L) (len : S.card ≤ 300) :
    #S * C.D ≤ C.asum l S + C.D := by
  obtain ⟨i, s, hs, rfl⟩ := hS
  obtain ⟨nd, card⟩ := shape_card hs
  have hi : i ∈ C.cells := sub i (by
    simp only [List.mem_toFinset, List.mem_map]; exact ⟨0, (shape_facts (mod_mem i) hs).1, by simp⟩)
  simp only [validCheck, force_eq, raw_land, raw_shr, raw_map, raw_mul, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true'] at hv
  rcases hv i hi s hs with hc | hc
  · exfalso
    have : (mask C.cells >>> i) &&& mask s = mask s := and_eq_iff.2 fun y hy => by
      rw [Nat.testBit_shiftRight]
      exact (testBit_mask _ _).2 (sub _ ((testBit_shape _ _ _).2
        ⟨by omega, by rwa [Nat.add_sub_cancel_left]⟩))
    rw [this, Nat.beq_refl] at hc
    exact absurd hc (by simp)
  · have := okLanes_iff _ _ _ _ hc l hl
    rw [(total_lane h _ (fun x hx => sub x (List.mem_toFinset.2 hx)) nd (by
      rw [← List.toFinset_card_of_nodup nd]; exact len) l).1] at this
    rwa [card]

theorem tiled_weight (h : C.cleanCheck = true) (hv : C.validCheck = true) {F : Finset ℕ} {m : ℕ}
    (hF : Tiled F m) (sub : ∀ x ∈ F, x ∈ C.cells) {l : ℕ} (hl : l < C.L) (len : F.card ≤ 300) :
    #F * C.D ≤ C.asum l F + m * C.D := by
  induction hF with
  | nil => simp
  | @cons S F m hS hd _ ih =>
    rw [card_union_of_disjoint hd] at len ⊢
    have h1 := piece_weight h hv hS (fun x hx => sub x (mem_union_left _ hx)) hl (by omega)
    have h2 := ih (fun x hx => sub x (mem_union_right _ hx)) (by omega)
    have h3 : C.asum l (S ∪ F) = C.asum l S + C.asum l F := sum_union hd
    rw [h3, add_mul, add_mul, one_mul]
    omega

theorem search_sound (h : C.cleanCheck = true) (hv : C.validCheck = true) {tot : ℕ}
    (small : ∀ l, lane l tot < 2 ^ 47) :
    ∀ (f i U k c Y m : ℕ) (F : Finset ℕ), (∀ y, y ∈ F ↔ i ≤ y ∧ U.testBit (y - i) = true) → (∀ x ∈ F, x ∈ C.cells) → c = #F → #F ≤ 300 →
      (∀ l, lane l Y + C.asum l F = lane l tot) → C.search tot f i U k c Y = true →
      Tiled F m → C.K < k + m
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, ok, _ => by simp [search] at ok
  | f + 1, i, U, k, c, Y, m, F, hU, sub, hc, len, inv, ok, hT => by
    rw [search] at ok
    have odd : Nat.beq (Nat.mod U 2) 1 = U.testBit 0 := by
      rw [Nat.testBit_zero, Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq]; rfl
    rw [odd] at ok
    cases hb : U.testBit 0 with
    | false =>
      rw [hb, Bool.cond_false, force_eq] at ok
      refine search_sound h hv small f (i + 1) _ k c Y m F (fun y => ?_) sub hc len inv ok hT
      rw [half_testBit, hU]
      constructor
      · rintro ⟨h1, h2⟩
        have h3 : y ≠ i := by rintro rfl; rw [Nat.sub_self, hb] at h2; exact absurd h2 (by simp)
        exact ⟨by omega, by rwa [show y - (i + 1) + 1 = y - i by omega]⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, by rwa [show y - (i + 1) + 1 = y - i by omega] at h2⟩
    | true =>
      rw [hb, Bool.cond_true] at ok
      obtain ⟨S, F', m', hS, hiS, hd, rfl, rfl, hT'⟩ := hT.pick ((hU i).2 ⟨le_rfl, by rwa [Nat.sub_self]⟩)
      have hS' := hS
      obtain ⟨j, s, hs, rfl⟩ := hS
      obtain ⟨nd, card⟩ := shape_card hs
      have hj : j ∈ (s.map (j + ·)).toFinset := by
        simp only [List.mem_toFinset, List.mem_map]
        exact ⟨0, (shape_facts (mod_mem j) hs).1, by simp⟩
      have hij : j = i := by
        have h1 := ((hU j).1 (mem_union_left _ hj)).1
        simp only [List.mem_toFinset, List.mem_map] at hiS
        obtain ⟨o, -, ho⟩ := hiS
        omega
      subst hij
      simp only [List.all_eq_true, force_eq, raw_land, raw_map, raw_add, raw_sub, raw_xor,
        Bool.or_eq_true, Bool.not_eq_true'] at ok
      have inside : U &&& mask s = mask s := and_eq_iff.2 fun y hy => by
        have := ((hU (j + y)).1 (mem_union_left _ ((testBit_shape _ _ _).2
          ⟨by omega, by rwa [Nat.add_sub_cancel_left]⟩))).2
        rwa [Nat.add_sub_cancel_left] at this
      rw [card_union_of_disjoint hd] at hc len
      have ok := ok s hs
      rw [inside, Nat.beq_refl] at ok
      have tl := total_lane h (s.map (j + ·))
        (fun x hx => sub x (mem_union_left _ (List.mem_toFinset.2 hx))) nd (by
          rw [← List.toFinset_card_of_nodup nd]; omega)
      have split : ∀ l, C.asum l ((s.map (j + ·)).toFinset ∪ F')
          = C.asum l (s.map (j + ·)).toFinset + C.asum l F' := fun l => sum_union hd
      have inv' : ∀ l, lane l (Y + C.total (s.map (j + ·))) + C.asum l F' = lane l tot := by
        intro l
        rw [lane_add fun l => ?_, (tl l).1, ← inv l, split l, add_assoc]
        have h1 := inv l; have h2 := small l
        rw [split l] at h1; rw [(tl l).1]; omega
      have hc' : c - s.length = #F' := by omega
      rcases ok with ok | ok | ok
      · exact absurd ok (by simp)
      · simp only [dead, force_eq, raw_mul, raw_add] at ok
        obtain ⟨l, hl, ok⟩ := someLane_iff _ _ _ _ _ ok
        have w := tiled_weight h hv hT' (fun x hx => sub x (mem_union_right _ hx))
          hl (by omega)
        have i2 := inv' l
        rw [hc'] at ok
        by_contra hcon
        have : (k + 1 + m') * C.D ≤ C.K * C.D := Nat.mul_le_mul_right _ (by omega)
        rw [add_mul] at this ok
        rw [add_mul] at ok this
        omega
      · have := search_sound h hv small f (j + 1) _ (k + 1) (c - s.length) _ m' F' (fun y => ?_)
          (fun x hx => sub x (mem_union_right _ hx)) hc' (by omega) inv' ok hT'
        · omega
        · rw [half_testBit, Nat.testBit_xor]
          have h1 := hU y
          have h2 := testBit_shape s j y
          have h3 : y ∈ F' → y ∉ (s.map (j + ·)).toFinset := fun hy hc => disjoint_left.1 hd hc hy
          rw [mem_union] at h1
          by_cases hy : j + 1 ≤ y
          · rw [show y - (j + 1) + 1 = y - j by omega]
            have h4 : j ≤ y := by omega
            simp only [h4, hy, true_and] at h1 h2 ⊢
            cases h5 : U.testBit (y - j) <;> cases h6 : (mask s).testBit (y - j) <;>
              simp only [h5, h6] at h1 h2 ⊢ <;> simp <;> tauto
          · simp only [hy, false_and, iff_false]
            intro hyF
            have h4 := (h1.1 (.inr hyF)).1
            obtain rfl : y = j := by omega
            exact h3 hyF hj

/-- **Soundness.** If the check succeeds, `K` stacks are not enough on the triangle of side `n`. -/
theorem lower (ok : C.check = true) : C.K < acquisition (T C.n) := by
  simp only [check, force_eq, Bool.and_eq_true, Nat.ble_eq] at ok
  obtain ⟨⟨⟨h, hv⟩, hn⟩, ok⟩ := ok
  obtain ⟨g, hr, hs⟩ := acquisition_attained (T C.n)
  have hT := reachable_tiled (by omega) hr
  rw [hs] at hT
  have mem : ∀ y, y ∈ univ.image (sl (n := C.n)) ↔ y ∈ C.cells := by
    intro y
    simp only [mem_image, mem_univ, true_and, mem_cells]
    constructor
    · rintro ⟨v, rfl⟩; exact ⟨v.1, v.1.2, v.2, v.2.2, rfl⟩
    · rintro ⟨r, hr, c, hc, rfl⟩; exact ⟨⟨⟨r, hr⟩, ⟨c, hc⟩⟩, rfl⟩
  have card : #(univ.image (sl (n := C.n))) = C.n * C.n := by
    rw [card_image_of_injective _ (sl_injective (by omega)), card_univ, card_triCell]
  have nd : C.cells.Nodup := by
    unfold cells
    rw [List.nodup_flatMap]
    refine ⟨fun r _ => List.nodup_range.map fun a b h => by simpa using h, ?_⟩
    refine List.nodup_range.imp_of_mem ?_
    intro a b ha hb hab x hx hy
    simp only [List.mem_map, List.mem_range] at hx hy ha hb
    obtain ⟨c, hc, rfl⟩ := hx
    obtain ⟨d, hd, e⟩ := hy
    omega
  have eqF : C.cells.toFinset = univ.image (sl (n := C.n)) := by
    ext y; rw [List.mem_toFinset, mem]
  have length : C.cells.length = #(univ.image (sl (n := C.n))) := by
    rw [← eqF, List.toFinset_card_of_nodup nd]
  have big : C.n * C.n ≤ 256 := Nat.mul_le_mul hn hn
  have tl := total_lane h C.cells (fun _ h => h) nd (by omega)
  have := search_sound h hv (fun l => ((tl l).2.trans_lt (by
      have : C.cells.length * 2 ^ 38 ≤ 256 * 2 ^ 38 := Nat.mul_le_mul_right _ (by omega)
      omega))) 700 0 _ 0 _ 0 _ _ (fun y => by rw [mem, testBit_mask]; simp)
    (fun x hx => (mem x).1 hx) length (by omega)
    (fun l => by rw [lane_zero, zero_add, (tl l).1, eqF]) ok hT
  omega
end Cert

def cert15 : Cert := ⟨15, 32, 1000000, 13, 0xa00000000000a00000000000a00000000000b00000000000a00000000000a00000000000a00000000000a00000000000a00000000000a00000000000a00000000000a00000000000a0000000f42400000000f42410000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42410000000f42410000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42410000000f70c10000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f4240000000082ca700000007fe270000000834ba00000007fb6b00000007ffb1000000081bc1000000085b40000000080d1b000000083c2800000007ff370000000853580000000846930000000847e00000000f42410000000f42410000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000a6d860000000ae6310000000a37b20000000aee660000000aeecb0000000a8c250000000aa0680000000acfc20000000b14b20000000ace470000000af8d80000000acc460000000acaf80000000f42410000000f42400000000f42400000000f42410000000f42400000000f42400000000f42400000000f42410000000f42400000000f42400000000f42400000000f42400000000f42400000000a47d900000009cf2d0000000a735b0000000a2d8d0000000a3aba0000000a75c20000000a0d080000000a04ec00000009d5600000000ae63100000009a61800000009bde600000009fc8c0000000f42410000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f424000000009568200000009cf2d00000009395a0000000970ce0000000970d8000000094c3d00000009a13000000009afdd00000009ee2e0000000a1c810000000a137b00000009fa6000000009fc8b0000000f42410000000f42400000000f42400000000f42410000000f42400000000f42400000000f42400000000f42410000000f42400000000f42400000000f42400000000f42400000000f42400000000a47d900000009cf2d0000000a735b0000000a31a70000000a3aba0000000a62240000000a37fd0000000a2c2e00000009b02d0000000a56b300000009a61800000009bde600000009bd080000000f42410000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42410000000f42400000000f42410000000f42400000000f42400000000f424000000009568200000009cf2d000000092ccb000000096cb30000000970d8000000094c3d00000009763b00000009889b00000009ee2e0000000947a80000000a137b00000009fa6000000009fc8b0000000f42410000000f42400000000f42400000000f42400000000f42410000000f42400000000f42400000000f42400000000f42400000000f42410000000f42400000000f42400000000f42400000000a47d900000009cf2d0000000a7feb0000000a31a70000000a3aba0000000a62240000000a37fd0000000a2c2f00000009b02d0000000a56b300000009a61800000009bde600000009bd080000000f42410000000f42400000000f42400000000f42400000000f42400000000f42400000000f42410000000f42410000000f42400000000f42410000000f42400000000f42400000000f424000000009b00e0000000a8688000000092ccb0000000a14760000000970d8000000094dc700000009763b00000009889b0000000aae640000000a16ec0000000a137b00000009fa6000000009fc8b0000000f42400000000f42410000000f42400000000f42400000000f42410000000f42400000000f42410000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000a78fd0000000a36d00000000a9c2d00000009ea060000000a3aba0000000a609a0000000a4b4b0000000a2c2f0000000a32620000000ac64e00000009a61800000009bde600000009bd080000000f42410000000f42400000000f42400000000f42400000000f42410000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000b0e990000000b0e0d0000000b1ceb0000000ab3c80000000aeecb0000000afea20000000ae8090000000acfc20000000b24320000000b06140000000af8d80000000acc460000000acaf80000000f42400000000f42410000000f42400000000f42400000000f42410000000f42400000000f42410000000f42400000000f42400000000f42400000000f42400000000f42400000000f424000000007f05200000008409500000007d9ab0000000844b000000007ffb100000007eddb0000000802d3000000080d1b000000083c2800000007e8e50000000853580000000846930000000847e00000000f42410000000f42400000000f42400000000f42400000000f42400000000f42400000000f42410000000f42410000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42410000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42410000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f424000000000000a00000000000a00000000000a00000000000a00000000000a00000000000a00000000000a00000000000a00000000000a00000000000a00000000000a00000000000a00000000000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f42410000000f42410000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f70c10000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000ae6310000000715a4000000070d910000000746e000000007429a0000000ac4640000000a5b670000000acfc200000007062300000007431400000006eef300000006fbb800000006fa6b00000012874c0000001657da000000164fc70000001689160000001684d000000012cae600000012b4e600000012dcd300000016485900000016854a000000163129000000163dee000000163ca10000000bea5e0000000ba0340000000c181f0000000b9abb0000000b96100000000bdca50000000b88e40000000ba7ae0000000b33b20000000bb70e0000000b385c0000000b71b30000000b71b300000010594400000010594400000010696a0000000ff6cb0000000fff5700000010377800000010b675000000101a2c0000001078450000000ffe6300000010a6a5000000108d1b000000108fb60000000ae6310000000ae6310000000ad7d60000000ae6310000000ad8f90000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf800000011704800000011704800000011872900000011746300000011865000000011776000000011b5ad00000011bcee000000114b1500000010e0ca000000119da6000000119b7b000000115e220000000ae6310000000ae6310000000ad7d60000000ae6310000000ad8f90000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf80000001170480000001170480000001167c2000000116c2e000000116778000000116599000000113ac0000000113a11000000117048000000109b6f000000115e23000000115f01000000115e220000000ae6310000000ae6310000000ad7d60000000ae6310000000ad8f90000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf90000000acc460000000acaf8000000117048000000117048000000118729000000117048000000118650000000118afe000000118ab80000001195ac000000117048000000117048000000119da6000000119b7b000000119da70000000ae6310000000ae6310000000ae4660000000ae6310000000ad8f90000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf90000001170480000001170480000001167c20000001170480000001167780000001165990000001165b5000000116154000000117048000000117048000000115e23000000115f01000000115e220000000ae6310000000ae6310000000ad7d60000000ae6310000000ad8f90000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf8000000117048000000117048000000118729000000117048000000118650000000118afe000000118ab80000001195ac000000117048000000117048000000119da6000000119b7b000000119da60000000ae6310000000ae6310000000ad7d60000000ae6310000000ad8f90000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf80000001116bc00000010b8ee0000001167c20000001128a70000001167780000001164100000001165b500000011615400000010b01200000010a104000000115e23000000115f01000000115e230000000ae6310000000ae6310000000ad7d60000000a860f0000000ad8f90000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf8000000113f240000001108a6000000116ae600000011b7e9000000118650000000118c8800000011776a0000001195ac00000010ee130000001100ad000000119da7000000119b7b000000119da60000000ae6310000000ae6310000000ad7d60000000ae6310000000ad8f90000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf90000000fe0990000001081200000000fb34b0000001089550000000fff570000000fdbac00000010059b000000101a2c0000001078450000000fd1bf00000010a6a5000000108d1b000000108fb50000000b85a10000000b35e90000000b8df60000000b8c140000000b96100000000b980e0000000b99af0000000ba7ae0000000b24320000000b95930000000b385c0000000b71b30000000b71b30000001350c70000001643ec00000013bc5e000000163fd1000000131a140000001365db0000001681ae000000167766000000164859000000169b9c000000163129000000126d61000000163ca10000000a95620000000701b60000000a571800000006fd9b0000000aad570000000a853b000000073f7800000007353000000007062300000007596600000006eef30000000acc4600000006fa6b0000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42410000000f42400000000f42400000000f42400000000f42410000000f42400000000f42400000000f42400000000f42400000000f42400000000f42410000000f42400000000f42400000000f42400000000f42400000000f4240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082ca700000007fe270000000834ba00000007fb6b00000007ffb1000000081bc1000000085b40000000080d1b000000083c2800000007ff370000000853580000000846930000000847e00000000f42410000000f42400000000f42400000000f42400000000f42410000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000b84890000000ba0340000000b5edc0000000ba2f00000000babe10000000b815d0000000c149c0000000ba7ae0000000c4ab60000000b8a690000000c5d3d0000000c17200000000c186e00000010594400000010594400000010696a00000010c3f300000010fde200000010ccf200000010b67500000010f21800000010784500000010c8df00000010a6a5000000108d1b000000108fb60000000ae6310000000ae6310000000ad7d60000000addfc0000000ac3280000000ac4640000000a5b670000000acfc20000000ab7b00000000ad1770000000a9d190000000acc460000000acaf80000000f42410000000f42410000000f42400000000f42400000000f42410000000f42400000000f42400000000f42410000000f42400000000f42400000000f42400000000f42400000000f42400000000ae6310000000ae6310000000ae4660000000ae6310000000ad8f90000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf80000000f42410000000f42410000000f77a20000000f465b0000000f7fef0000000f8d0b0000000fb73c0000000fd2330000000f95f500000010171a0000000fc1480000000fbb360000000fc1490000000ae6310000000ae6310000000ae4660000000ae6310000000ad8f90000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf80000000f42410000000f42400000000f42400000000f42400000000f42410000000f42400000000f42410000000f42400000000f42400000000f42410000000f42410000000f42400000000f42400000000ae6310000000ae6310000000ad7d60000000ae6310000000ad8f90000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf90000000acc460000000acaf80000000f42400000000f42410000000f4bac0000000f42400000000f61180000000f67a60000000f67440000000f76990000000f42400000000f42410000000f81c40000000f7ebb0000000f81c40000000ae6310000000ae6310000000aeaad0000000ae6310000000ad8f90000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf80000000f42410000000f42400000000f5b5f0000000f42400000000f61180000000f67a60000000f67440000000f76990000000f42410000000f42400000000f81c50000000f7ebb0000000f81c50000000ae6310000000ae6310000000ad7d60000000ae6310000000ad8f90000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf90000000f42410000000f42400000000f42400000000f42400000000f42400000000f42400000000f42410000000f42410000000f42410000000f42410000000f42400000000f42400000000f42400000000ae6310000000ae6310000000ae1420000000ae6310000000ad8f90000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf90000000f9bcd0000000ff99b0000000fb34b0000000fea030000000f7fef0000000f8e940000000f8c470000000faaf10000001002760000001011850000000fc1490000000fc08c0000000fc1480000000ae6310000000ae6310000000ae1420000000ae6310000000ad8f90000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf80000000f42400000000f42400000000f42400000000f42410000000f42410000000f42400000000f42410000000f42400000000f42410000000f42400000000f42400000000f42400000000f42400000000abdc90000000a96790000000a9c2d0000000a860f0000000ac3280000000aadb20000000ac49f0000000acfc20000000aa8300000000ac64e0000000a9d190000000acc460000000acaf800000010fa5800000010812000000011617b00000010895500000010fde2000000113f6f00000010fe1600000010f2180000001078450000001100ad00000010a6a5000000108d1b000000108fb50000000bacf10000000c4ced0000000b8df60000000bfadd0000000babe10000000b980e0000000bab640000000ba7ae0000000c5a360000000b95930000000c5d3d0000000c17200000000c186d0000000f42400000000f42400000000f42400000000f42400000000f42410000000f42400000000f42400000000f42400000000f42400000000f42400000000f42410000000f42400000000f424000000007f05200000008409500000007d9ab0000000844b000000007ffb100000007eddb0000000802d3000000080d1b000000083c2800000007e8e50000000853580000000846930000000847e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ad35b0000000ae6310000000af0f50000000ae6310000000ad8f90000000ae76e0000000a14b00000000acfc200000009fdae0000000afaeb00000009d3f70000000a26d80000000a243e0000000f42410000000f42410000000f42400000000f42400000000f42400000000f42400000000f42410000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000ae6310000000ae6310000000ae4660000000ae6310000000ad8f90000000ad62a0000000ad6540000000acfc20000000ad6b10000000ae6310000000acaf80000000acc460000000acaf800000010a0cc00000010911200000011777600000010cc28000000118f560000001150f400000011b5ad0000001161540000001160c8000000117aa5000000119da7000000115454000000115e220000000ae6310000000ae6310000000ae4660000000ae6310000000ad8f90000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf80000001011bd0000001021770000000f5b5f0000000ff6cb0000000f9ec70000000fb3f90000000fb73c0000000faaf10000000fbe420000000f4c9e0000000fc1490000000fc5e20000000fc1490000000ae6310000000ae6310000000ad7d60000000b05600000000ad8f90000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf90000000acc460000000acaf800000010a0cc000000109112000000113585000000109875000000110af200000010f3e100000010c5c500000010d16100000010a09200000010911200000010df1a00000010db5f00000010df1a0000000ae6310000000ae6310000000ae4660000000ae6310000000ad8f90000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf80000001011bd000000102177000000102456000000101a140000000fdc750000000ffec3000000102c37000000103ae3000000102177000000102177000000104050000000103ed70000001040510000000ae6310000000ae6310000000ae78a0000000ae6310000000ae3e20000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf800000010a0cc000000109112000000108f1900000010987500000010e13200000010ce7b00000010a0c1000000109d09000000109112000000109112000000109f97000000109ee5000000109f970000000ae6310000000ae6310000000aeaad0000000ae6310000000ae3e20000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf90000000acc460000000acaf80000001011bd0000001021770000001014a2000000101a140000000fdc750000000ffec3000000102c37000000103ae3000000102177000000102177000000104050000000103ed70000001040500000000ae6310000000ae6310000000ae1420000000ae6310000000ad8f90000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf800000010a0cc00000010911200000010cde6000000109875000000110af200000010f3e100000010c5c500000010d16100000010911200000010911200000010df1a00000010e0b500000010df1b0000000ae6310000000ae6310000000ace6b0000000ae6310000000ad8f90000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000ac6f00000000acaf80000000fb8310000000f6a1c0000000f9a2c0000000f72510000000f9ec70000000fb2700000000fe2310000000fd2330000000f61410000000f52320000000fc1490000000fc08c0000000fc1490000000ae6310000000ae6310000000ae1420000000ae6310000000ad8f90000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf8000000119798000000119824000000118d7100000011a05900000011744400000011b063000000113336000000113a11000000118f4900000011803a000000119da7000000119b7b000000119da60000000ae6310000000ae6310000000ad7d60000000ae6310000000ad8f90000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf90000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000ae74900000009f7090000000b1ceb0000000a44ff0000000ad8f90000000afea20000000ad6540000000acfc200000009ee2e0000000b061400000009d3f70000000a26d80000000a243e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab1800000000aae6300000009bd3c0000000a10d40000000948fb00000009ab6b0000000a98c000000009889b0000000ae6310000000955350000000acaf90000000aaa7a0000000aa3460000000f42400000000f42400000000f42400000000f42400000000f42410000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42410000000f42400000000ae6310000000ae6310000000ae4660000000addfc0000000ac3280000000ad5a70000000ad6540000000acfc20000000ab7b00000000ae6310000000acaf80000000acc460000000acaf800000010a0cc000000109112000000116ae600000010cc28000000115e72000000113fb1000000113ac0000000116154000000118f490000001165eb000000115e22000000115454000000115e220000000ae6310000000ae6310000000ae4660000000ae6310000000ad8f90000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf80000000f42410000000f42410000000f42400000000f42410000000f42410000000f42400000000f42400000000f42410000000f42410000000f42400000000f42410000000f42400000000f42400000000ae6310000000ae6310000000ae4660000000ae6310000000ad8f90000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf8000000102f39000000102177000000102132000000102e9800000010a8f800000010830d000000102d05000000103ae3000000102177000000102177000000104051000000103ed70000001040510000000ae6310000000ae6310000000aeaad0000000ae6310000000ad8f90000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf80000000fb3d30000000fb1dc0000000fad030000000fac1d0000000f99520000000fb3140000000fdb000000000fd8be0000000fb1dc0000000fb1dc0000000fe10a0000000fdec90000000fe10a0000000ae6310000000ae6310000000ae4660000000ae6310000000ad8f90000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf90000000acc460000000acaf80000000fa02b0000000fb1dc0000000fb34b0000000fb0370000000f99520000000fb3550000000fb87b0000000fd8be0000000fb1dc0000000fb1dc0000000fe10b0000000fdec90000000fe10b0000000ae6310000000ae6310000000aeaad0000000ae6310000000ad8f90000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf80000001042e1000000102177000000102dc1000000102a7e00000010a8f80000001082cc000000104f8a000000103ae3000000102177000000102177000000104051000000103ed70000001040510000000ae6310000000ae6310000000ae1420000000ae6310000000ad8f90000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf80000000f42400000000f42400000000f42400000000f42400000000f42410000000f42400000000f42410000000f42400000000f42410000000f42400000000f42410000000f42400000000f42400000000ae6310000000ae6310000000ae1420000000ae6310000000ad8f90000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf80000001148f800000011486c00000011617b000000114037000000115e72000000114034000000113336000000116154000000115148000000116057000000115e22000000115f01000000115e220000000abee10000000ae6310000000ad7d60000000ae6310000000ac3280000000ad62a0000000ac49f0000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf90000000f42400000000f42400000000f42400000000f42400000000f42410000000f42400000000f42400000000f42400000000f42400000000f42400000000f42410000000f42400000000f4240000000092e1a0000000abe5500000008cb730000000a705f00000009640d00000008d8fc00000009a8ba00000009afdd0000000ac7310000000917d30000000acaf90000000a63530000000a63c20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a8bd30000000aae6300000009e2ea0000000addfc0000000a78690000000a636c0000000915770000000a608700000008e6aa0000000a492500000008ee9b000000095f9f0000000955d10000000f42400000000f42410000000f42400000000f42400000000f42400000000f42400000000f42410000000f42400000000f42400000000f42400000000f42410000000f42410000000f42400000000ae6310000000ae6310000000ae4660000000ae6310000000aeecb0000000ad62a0000000ad6540000000acfc20000000ad6b10000000ae6310000000acaf80000000acc460000000acaf80000001170480000001170480000001177760000001180b200000011a52700000011b16900000011782d0000001195ac000000117fc8000000117048000000119da7000000119b7b000000119da70000000ae6310000000ae6310000000ae4660000000addfc0000000aeecb0000000ad5a70000000ad6540000000acfc20000000ad6b10000000ae6310000000acaf80000000acc460000000acaf80000000f42400000000f42410000000f42400000000f42410000000f42410000000f42400000000f79cf0000000f76990000000f51c10000000f42400000000f81c50000000f7ebb0000000f81c40000000ae6310000000ae6310000000aedd10000000ae6310000000aeecb0000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf90000000acc460000000acaf800000010834f000000109112000000108bf5000000108c25000000103e70000000107019000000108d68000000109d09000000109112000000109112000000109f96000000109ee5000000109f960000000ae6310000000ae6310000000ae78a0000000ae6310000000aeecb0000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf80000000fbda70000000fb1dc0000000fb9930000000fbc870000001051e60000001011b70000000fcbd40000000fd8be0000000fb1dc0000000fb1dc0000000fe10b0000000fdec90000000fe10b0000000ae6310000000ae6310000000ae78a0000000ae6310000000aeecb0000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf80000001096f80000001091120000001088d100000010880b000000103e70000000106fd800000010afee000000109d09000000109112000000109112000000109f96000000109ee5000000109f960000000ae6310000000ae6310000000aeaad0000000ae6310000000aeecb0000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf90000000f42400000000f42410000000f42400000000f42400000000f42410000000f42400000000f46790000000f76990000000f42400000000f42400000000f81c50000000f7ebb0000000f81c50000000abee10000000ae6310000000ae1420000000ae6310000000aeecb0000000ad62a0000000ac49f0000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf800000011bee9000000117048000000118d7100000011704800000011a52700000011b06300000011ceed0000001195ac000000117048000000117048000000119da7000000119b7b000000119da70000000ae6310000000ae6310000000ae1420000000ae6310000000aeecb0000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf80000000f42400000000f42410000000f42400000000f42400000000f42400000000f42400000000f42410000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000a979100000008e0050000000ae142000000092dfb0000000a78690000000ad5660000000aa1350000000a608700000008d72a0000000a868800000008ee9a0000000954f30000000955d100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009e20400000009cf2d00000009bd3c000000095c4a000000091d58000000094af60000000ad6410000000954430000000ac731000000095f920000000acaf80000000a63530000000a63c20000000f42400000000f42400000000f42400000000f42410000000f42400000000f42400000000f42410000000f42400000000f42410000000f42400000000f42400000000f42400000000f42400000000ae6310000000ae6310000000ae4660000000addfc0000000ac3280000000ad5a70000000ad6540000000acfc20000000ae6310000000ae6310000000acaf90000000acc460000000acaf9000000117048000000117048000000116ae600000011681300000010e811000000113fb1000000117840000000116154000000117048000000117048000000115e22000000115f01000000115e220000000ae6310000000ae6310000000ae78a0000000ae6310000000ac3280000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf90000000f42410000000f42400000000f42400000000f5adf0000000fff570000000fb3f90000000f42410000000f76990000000f51c10000000f42400000000f81c50000000f7ebb0000000f81c40000000ae6310000000ae6310000000ae4660000000ae6310000000ac3280000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf90000000acc460000000acaf9000000102f39000000102177000000101e0e000000100dc50000000febe10000001011550000001064a7000000103ae3000000102177000000102177000000104050000000103ed70000001040510000000ae6310000000ae6310000000ae78a0000000ae6310000000ac3280000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf80000001007e9000000102177000000101e0e000000102a7e0000000febe10000001011d80000001003c1000000103ae3000000102177000000102177000000104050000000103ed70000001040510000000ae6310000000ae6310000000ae1420000000ae6310000000ac3280000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf80000000f7d390000000f42410000000f4bac0000000f42400000000fff570000000fb3340000000f92430000000f76990000000f42410000000f42400000000f81c50000000f7ebb0000000f81c50000000ae6310000000ae6310000000ae78a0000000ae6310000000ac3280000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf80000001183f000000011704800000011745200000011704800000010e811000000113f6f000000117eeb000000116154000000117048000000117048000000115e22000000115f01000000115e230000000abee10000000ae6310000000ad7d60000000ae6310000000ac3280000000ad62a0000000ac49f0000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf80000000f42400000000f42410000000f42400000000f42400000000f42410000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000906ca0000000ae63100000008c2080000000aa070000000091d5800000008d8fc000000090d030000000954430000000ae6310000000927c40000000acaf90000000a63530000000a63c200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009bc5700000009cf2d00000009e2ea0000000a4a460000000b1a6d0000000a63ef00000008d7f70000000a608700000008d72a0000000a3ec800000008ee9b0000000954f30000000955d10000000f42410000000f42410000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42410000000f42410000000f42400000000f42400000000f42400000000ae6310000000ae6310000000c34620000000aee660000000b1a6d0000000ad62a0000000ad6540000000acfc20000000ad6b10000000ae6310000000acaf80000000acc460000000acaf8000000117048000000117048000000117dbd0000001180b20000001272cf00000011b16900000011afe30000001195ac000000117fc8000000117048000000119da6000000119b7b000000119da70000000ae6310000000ae6310000000aedd10000000ae6310000000b1a6d0000000ad5a70000000ad6410000000acfc20000000ad6b10000000ae6310000000acaf80000000acc460000000acaf90000000f42400000000f42400000000f42400000000f42410000000f42400000000f42400000000f42400000000f42410000000f42400000000f42410000000f42400000000f42410000000f42400000000ae6310000000ae6310000000aedd10000000aee660000000b1a6d0000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf800000010d1f000000010911200000010a1f000000010cdcc00000012864500000011538a00000011000400000010d16100000010fccd00000010911200000010df1b00000010db5f00000010df1b0000000ae6310000000ae6310000000aedd10000000ae6310000000b1a6d0000000ad62a0000000ad6540000000acfc20000000ae6310000000ae6310000000acaf90000000acc460000000acaf80000000f42410000000f42400000000f42400000000f42400000000f42400000000f42400000000f42410000000f42400000000f42410000000f42400000000f42400000000f42410000000f42400000000abee10000000ae6310000000aeaad0000000aee660000000b1a6d0000000ad62a0000000ac49f0000000acfc20000000ae6310000000ae6310000000acaf90000000acc460000000acaf80000001183f000000011704800000015bc3200000017c9220000001272cf00000011b1280000001183380000001195ac000000117048000000117048000000119da6000000119b7b000000119da60000000ae6310000000ae6310000000aedd10000000b0f390000000d603d0000000f42400000000ad6540000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf80000000f42410000000f42410000000f42400000000f42410000000f42400000000f42400000000f42400000000f42400000000f42400000000f42410000000f42400000000f42400000000f42400000000abee100000008b8290000000aeaad00000008fdea0000000b1a6d0000000ad62a0000000ab2ea0000000a608700000008b8290000000a769600000008ee9b0000000954f30000000955d100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009e20400000009cf2d000000086d40000000094be0000000084fb1000000094a730000000ad6410000000954430000000ad6b1000000095f920000000acaf80000000a63530000000a63c20000000f42400000000f42400000000f42400000000f42410000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000ae6310000000ae6310000000ade1e0000000addfc0000000a6be20000000ad5a70000000ad6540000000acfc20000000ae6310000000ae6310000000acaf90000000acc460000000acaf9000000105944000000105944000000105fff000000119950000000132fe500000011b0e600000011409e000000114db30000001170480000001100ad000000115e230000001159ab000000115e230000000ae6310000000ae6310000000ad18f0000000abd2900000009386a0000000a64720000000ad6410000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf8000000105944000000105944000000105fff0000000f42410000000f42410000001096640000000fb1990000000fbe920000000fadfc0000000fb1dc0000000fc1490000000fc08c0000000fc1480000000ae6310000000ae6310000000ade1e0000000addfc0000000a6be20000000ad62a0000000ad6540000000acfc20000000a89f60000000ae6310000000acaf80000000acc460000000acaf80000000f42410000000f42400000000f424000000017c922000000132fe50000000fa01f0000000f947d0000000fbe920000000fa63b0000000fb1dc0000000fc1480000000fc08c0000000fc1490000000ae6310000000ae6310000000ad4b20000000aa07000000009386a0000000a64720000000ad6410000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf80000008953f00000001170480000008953f00000000f42400000000f42410000001235f50000001180fe000000114db30000001168880000001100ad000000115e230000001159ab000000115e230000000abee10000000f424000000006963e00000004cae30000000a6be20000000ad62a0000000ac49f0000000acfc20000000ae6310000000ae6310000000acaf90000000acc460000000acaf80000000f42410000000f42410000000f42400000000f193800000010e8110000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f424000000008df7a0000000ae63100000008ac0d0000000aa0700000000609e1000000046c2100000008fb4d0000000954430000000ae6310000000927c40000000acaf90000000a63530000000a63c20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ad35b0000000ae6310000000c50a40000000a5aaf0000000bc8f90000000a647200000008d7f70000000a742800000008c7aa0000000aae6300000008ee9b000000095a490000000955d10000000f42410000000f42400000000f42400000000f42400000000f42410000000f42400000000f42400000000f42400000000f42410000000f42410000000f42400000000f42400000000f42400000000b84890000000f42400000000c50a40000000b5d2f0000000bc8f90000000f42400000000ad6410000000acfc20000000ad6b10000000b55cc0000000acaf80000000acc460000000acaf800000012874c00000016e35c0000001407ba00000011704800000012472c00000011b16900000011afe300000011a94d00000011704800000011dfe3000000119da600000011c7f3000000119da60000000bea5e0000000ae6310000000f42400000000cb1bf0000000bc8f90000000a64720000000ad6410000000acfc20000000ae6310000000c6cd00000000acaf80000000acc460000000acaf80000000f42410000000f424000000013bf820000000fc17300000012472c0000000f42400000000f42410000000f42400000000f42410000000f42410000000f42410000000f42400000000f42400000000a6d860000000f42410000000ac4ff0000000f42400000000bc8f90000000a64720000000ac49f0000000acfc20000000ae6310000000ae6310000000acaf80000000acc460000000acaf80000008953f00000008953f00000008953f00000000f42400000000f4241000000189fff00000011812500000011a94d000000117808000000136682000000119da600000011c7f3000000115e220000008953f00000008953f00000008953f00000008953f00000008953f00000008953f00000000ad6540000000f42400000000f32c00000000dbba10000000acaf80000000acc460000000acaf90000008953f00000000f42410000008953f00000008953f00000008953f00000008953f00000000f42410000001410590000000f42410000000f42400000000f42400000000f42400000000f42400000000ae631000000045c1a0000008953f00000008953f00000008953f00000008953f00000000ac49f0000000a742800000008bfe90000000ae63100000008ee9b000000095a490000000955d1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082ca7000000045c1a00000005e34300000008ccad0000000766f700000004ddd90000000ad6540000000940a20000000ae63100000008805c0000000acaf90000000a5dfd0000000a63c20000000f4240000000139e500000000f42400000000f42400000000ecde40000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000f42400000000ae631000000068a22000000095f080000000abd29000000084fb10000000a64720000000ad6540000000acfc20000000c04f50000000ae6310000000acaf80000000acc460000000acaf90000000f4241000000139e500000008953f00000000f4241000000132fe500000018fdde0000000f94a400000012259e000000117fc80000000f42400000000fc14800000011a0d1000000108fb5000000082ca7000000045c1a00000000000a00000008ccad000000084fb10000000f42400000000ad62d0000000acfc20000000ad6b100000008805c0000000acaf80000000a5dfd0000000acaf90000008954400000008954400000000f42400000008953f00000000ecde40000000ad62a0000001180fe0000000ee6a60000000f424100000013d61e000000115e2300000010c440000000108fb600000089544000000089544000000089544000000000000a0000000766f7000000046c210000000ac49f0000000acfc20000000ae631000000095f920000000acaf80000000acc460000000acaf90000008954400000008954400000008954400000008954400000008954400000008954400000000f422d0000008953f00000000afd710000000df36f0000000f42400000000f42400000000f424000000089544000000089544000000089544000000089544000000089544000000089544000000008e9ac00000000000a0000000ad6b100000007318a0000000acaf90000000a5dfd0000000aa3460000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008954400000008954400000008954400000008954400000008954400000008954400000000a83f10000000a74280000000799650000000f42400000000a8b75000000095a490000000a243e0000008954400000008954400000008954400000008954400000008954400000008954400000000f42400000000f42400000000f42410000000f42400000000f42400000000f42400000000f42400000008954400000008954400000008954400000008954400000008954400000008954400000000ad6540000000db3200000000d14390000000f42400000000b4a000000000a5dfd0000000acaf9000000895440000000895440000000895440000000895440000000895440000000895440000000181a1900000010d1610000001170480000001a6035000000133a8100000012a485000000126c140000008954400000008954400000008954400000008954400000008954400000008954400000008953f00000001543df0000000f42400000001366820000008953f00000000a5dfd0000000acaf90000008954400000008954400000008954400000008954400000008954400000008954400000008953f00000008953f00000008953f00000008953f00000008953f00000000f42400000000f42400000008954400000008954400000008954400000008954400000008954400000008954400000000ad6540000008953f00000008953f00000008953f000000008ee9b0000000a36db0000000a243e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000895440000000895440000000895440000000895440000000895440000000895440000000092a46000000065d4400000009d6ed00000000000a0000000f42400000000acc460000000995550000008954400000008954400000008954400000008954400000008954400000008954400000000f424000000018273d0000000f42400000001e847600000008af160000000f424000000015adb80000008954400000008954400000008954400000008954400000008954400000008954400000000618050000000acfc200000014ad940000000f424000000015d56b0000000a5dfd0000000b59e100000089544000000089544000000089544000000089544000000089544000000089544000000089544000000004728900000000000a00000000000a00000000000a0000001132880000000f424000000089544000000089544000000089544000000089544000000089544000000089544000000089544000000089544000000089544000000089544000000089544000000009efb4000000099555000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000895440000000895440000000895440000000895440000000895440000000895440000000895440000000895440000000895440000000895440000000895440000000095a4900000005acf60000008954400000008954400000008954400000008954400000008954400000008954400000008954400000008954400000008954400000008954400000008954400000008954400000000f4240000000895440000000895440000000895440000000895440000000895440000000895440000000895440000000895440000000895440000000895440000000895440000000895440000000099555000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000895440000000895440000000895440000000895440000000895440000000895440000000895440000000895440000000895440000000895440000000895440000000895440000000895440⟩

/-- 32 stacks are not enough on the triangle of side 15. -/
theorem T_15_needs_more_than_32_stacks : 32 < acquisition (T 15) :=
  Cert.lower (C := cert15) (by decide +kernel)

/-- A game that ends with 33 stacks. -/
def moves_T_15 : List (Cell × Cell) := [
  ((14, 0), (14, 1)), ((14, 2), (14, 1)), ((14, 28), (14, 27)), ((13, 26), (14, 27)),
  ((1, 0), (1, 1)), ((0, 0), (1, 1)), ((6, 2), (6, 1)), ((6, 0), (6, 1)),
  ((5, 1), (5, 0)), ((5, 0), (6, 1)), ((14, 9), (14, 10)), ((14, 12), (14, 11)),
  ((13, 10), (14, 11)), ((14, 10), (14, 11)), ((8, 16), (9, 17)), ((10, 19), (9, 18)),
  ((9, 18), (9, 17)), ((9, 16), (9, 17)), ((11, 5), (11, 4)), ((12, 6), (12, 5)),
  ((11, 4), (12, 5)), ((12, 4), (12, 5)), ((11, 18), (12, 19)), ((12, 17), (12, 18)),
  ((12, 18), (12, 19)), ((12, 20), (12, 19)), ((4, 4), (5, 5)), ((6, 7), (5, 6)),
  ((5, 4), (5, 5)), ((5, 6), (5, 5)), ((7, 6), (7, 5)), ((7, 4), (7, 5)),
  ((6, 5), (6, 4)), ((5, 2), (6, 3)), ((6, 3), (6, 4)), ((7, 5), (6, 4)),
  ((11, 8), (12, 9)), ((12, 7), (12, 8)), ((13, 8), (13, 9)), ((13, 9), (12, 8)),
  ((12, 10), (12, 9)), ((12, 9), (12, 8)), ((10, 18), (10, 17)), ((10, 14), (10, 15)),
  ((11, 17), (10, 16)), ((10, 17), (10, 16)), ((9, 14), (10, 15)), ((10, 15), (10, 16)),
  ((13, 23), (13, 24)), ((14, 24), (14, 25)), ((12, 24), (13, 25)), ((13, 25), (13, 24)),
  ((14, 26), (14, 25)), ((14, 25), (13, 24)), ((2, 0), (2, 1)), ((1, 2), (2, 3)),
  ((3, 3), (2, 2)), ((2, 1), (2, 2)), ((2, 4), (2, 3)), ((2, 3), (2, 2)),
  ((12, 0), (13, 1)), ((13, 3), (13, 2)), ((14, 4), (14, 3)), ((13, 0), (13, 1)),
  ((14, 3), (13, 2)), ((13, 1), (13, 2)), ((7, 0), (7, 1)), ((8, 1), (8, 2)),
  ((7, 3), (7, 2)), ((7, 1), (7, 2)), ((8, 4), (8, 3)), ((8, 2), (8, 3)),
  ((7, 2), (8, 3)), ((13, 11), (13, 12)), ((14, 15), (13, 14)), ((12, 12), (13, 13)),
  ((13, 14), (13, 13)), ((14, 14), (14, 13)), ((14, 13), (13, 12)), ((13, 12), (13, 13)),
  ((8, 12), (8, 13)), ((7, 14), (8, 15)), ((9, 15), (8, 14)), ((8, 15), (8, 14)),
  ((7, 13), (7, 12)), ((7, 12), (8, 13)), ((8, 14), (8, 13)), ((13, 4), (13, 5)),
  ((14, 5), (14, 6)), ((13, 7), (13, 6)), ((14, 8), (14, 7)), ((13, 5), (13, 6)),
  ((14, 6), (14, 7)), ((13, 6), (14, 7)), ((12, 22), (12, 21)), ((10, 20), (11, 21)),
  ((12, 23), (11, 22)), ((11, 22), (11, 21)), ((11, 19), (11, 20)), ((12, 21), (11, 20)),
  ((11, 21), (11, 20)), ((3, 2), (4, 3)), ((3, 1), (3, 0)), ((5, 3), (4, 2)),
  ((4, 0), (4, 1)), ((3, 0), (4, 1)), ((4, 3), (4, 2)), ((4, 1), (4, 2)),
  ((4, 8), (4, 7)), ((3, 4), (4, 5)), ((3, 5), (3, 6)), ((3, 6), (4, 7)),
  ((5, 7), (4, 6)), ((4, 5), (4, 6)), ((4, 7), (4, 6)), ((12, 2), (12, 3)),
  ((10, 0), (11, 1)), ((12, 1), (11, 0)), ((11, 0), (11, 1)), ((11, 3), (11, 2)),
  ((12, 3), (11, 2)), ((11, 2), (11, 1)), ((14, 20), (14, 21)), ((13, 22), (13, 21)),
  ((14, 23), (14, 22)), ((14, 22), (14, 21)), ((13, 19), (13, 20)), ((13, 21), (13, 20)),
  ((13, 20), (14, 21)), ((7, 11), (6, 10)), ((5, 9), (5, 10)), ((6, 12), (6, 11)),
  ((5, 10), (6, 11)), ((5, 8), (6, 9)), ((6, 9), (6, 10)), ((6, 11), (6, 10)),
  ((10, 2), (10, 3)), ((9, 3), (9, 2)), ((10, 1), (9, 0)), ((10, 3), (9, 2)),
  ((8, 0), (9, 1)), ((9, 0), (9, 1)), ((9, 2), (9, 1)), ((13, 15), (13, 16)),
  ((14, 16), (14, 17)), ((13, 18), (13, 17)), ((13, 17), (13, 16)), ((14, 19), (14, 18)),
  ((14, 18), (14, 17)), ((13, 16), (14, 17)), ((11, 12), (11, 11)), ((10, 8), (11, 9)),
  ((10, 9), (10, 10)), ((10, 10), (11, 11)), ((12, 11), (11, 10)), ((11, 9), (11, 10)),
  ((11, 11), (11, 10)), ((10, 11), (9, 10)), ((8, 10), (9, 11)), ((9, 10), (9, 11)),
  ((10, 12), (10, 13)), ((9, 13), (9, 12)), ((10, 13), (9, 12)), ((9, 12), (9, 11)),
  ((9, 9), (9, 8)), ((9, 6), (9, 7)), ((8, 5), (8, 6)), ((8, 8), (8, 7)),
  ((8, 7), (8, 6)), ((9, 8), (9, 7)), ((8, 6), (9, 7)), ((6, 8), (7, 9)),
  ((8, 9), (7, 8)), ((8, 11), (7, 10)), ((7, 10), (7, 9)), ((6, 6), (7, 7)),
  ((7, 7), (7, 8)), ((7, 8), (7, 9)), ((10, 4), (10, 5)), ((9, 5), (9, 4)),
  ((10, 7), (10, 6)), ((9, 4), (10, 5)), ((11, 6), (11, 7)), ((11, 7), (10, 6)),
  ((10, 5), (10, 6)), ((12, 16), (12, 15)), ((12, 13), (12, 14)), ((11, 13), (11, 14)),
  ((12, 14), (12, 15)), ((11, 16), (11, 15)), ((11, 15), (11, 14)), ((11, 14), (12, 15))]

theorem T_15_at_most_33_stacks : acquisition (T 15) ≤ 33 :=
  checker_sound (triLayout 15) (moves := moves_T_15) (by decide +kernel)

/-- The triangle of side 15 needs exactly 33 stacks. -/
theorem T_15_needs_exactly_33_stacks : acquisition (T 15) = 33 :=
  le_antisymm T_15_at_most_33_stacks T_15_needs_more_than_32_stacks

end Stacking
#print axioms Stacking.T_15_needs_more_than_32_stacks
#print axioms Stacking.T_15_at_most_33_stacks
#print axioms Stacking.T_15_needs_exactly_33_stacks
