import Mathlib

/-! Weighted scoring committees with three alternatives (Kurz, arXiv 2612.34911, Section 6).
For every n ≥ 5 there is a game whose set of realizing parameters s is not connected. Candidate, unreviewed. -/

namespace Committee
open Equiv

/-- A voter's ranking is a permutation `r`; `r a` is the position of alternative `a` (0 = best).
Weighted score of `a` under the scoring vector (1, s, 0). -/
noncomputable def score {n : ℕ} (s : ℝ) (w : Fin n → ℝ) (π : Fin n → Perm (Fin 3)) (a : Fin 3) : ℝ :=
  ∑ i, w i * (![1, s, 0] : Fin 3 → ℝ) (π i a)

/-- `a` is the smallest alternative with maximal score (ties are broken lexicographically). -/
def IsWinner {n : ℕ} (s : ℝ) (w : Fin n → ℝ) (π : Fin n → Perm (Fin 3)) (a : Fin 3) : Prop :=
  (∀ b, score s w π b ≤ score s w π a) ∧ ∀ b, b < a → score s w π b < score s w π a

/-- `w` realizes the game `g` at `s`: w₀ ≥ w₁ ≥ … ≥ 0, w ≠ 0, and `g` picks the winner at every profile. -/
def Realizes {n : ℕ} (g : (Fin n → Perm (Fin 3)) → Fin 3) (s : ℝ) (w : Fin n → ℝ) : Prop :=
  Antitone w ∧ (∀ i, 0 ≤ w i) ∧ w ≠ 0 ∧ ∀ π, IsWinner s w π (g π)

/-- The set S_g of all s in [0,1] at which `g` can be realized. -/
def S {n : ℕ} (g : (Fin n → Perm (Fin 3)) → Fin 3) : Set ℝ :=
  {s | 0 ≤ s ∧ s ≤ 1 ∧ ∃ w, Realizes g s w}

/-! ### Integer side -/
def pt (p q : ℕ) : Fin 3 → ℕ | 0 => q | 1 => p | 2 => 0

def win (x y z : ℕ) : Fin 3 :=
  if y ≤ x then (if z ≤ x then 0 else 2) else (if z ≤ y then 1 else 2)

def L : List (Fin 3 × Fin 3 × Fin 3) := [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]

def chk : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], x, y, z, x', y', z' => win x y z == win x' y' z'
  | (u, v) :: t, x, y, z, x', y', z' => L.all fun r =>
      chk t (x + u * pt 62 251 r.1) (y + u * pt 62 251 r.2.1) (z + u * pt 62 251 r.2.2)
        (x' + v * pt 50 199 r.1) (y' + v * pt 50 199 r.2.1) (z' + v * pt 50 199 r.2.2)

theorem perm_mem (r : Perm (Fin 3)) : (r 0, r 1, r 2) ∈ L := by revert r; decide

theorem chk_step {u v t x y z x' y' z'} (h : chk ((u, v) :: t) x y z x' y' z' = true) (r : Perm (Fin 3)) :
    chk t (x + u * pt 62 251 (r 0)) (y + u * pt 62 251 (r 1)) (z + u * pt 62 251 (r 2))
        (x' + v * pt 50 199 (r 0)) (y' + v * pt 50 199 (r 1)) (z' + v * pt 50 199 (r 2)) = true := by
  have := (List.all_eq_true.mp h) _ (perm_mem r)
  exact this

theorem chk_all : chk [(1329,2807),(1201,2521),(948,1946),(210,408),(114,230)] 0 0 0 0 0 0 = true := by
  decide +kernel

def W₁ : Fin 5 → ℕ := ![1329, 1201, 948, 210, 114]
def W₂ : Fin 5 → ℕ := ![2807, 2521, 1946, 408, 230]

def X (W : Fin 5 → ℕ) (p q : ℕ) (ρ : Fin 5 → Perm (Fin 3)) (a : Fin 3) : ℕ := ∑ i, W i * pt p q (ρ i a)

def G (ρ : Fin 5 → Perm (Fin 3)) : Fin 3 := win (X W₁ 62 251 ρ 0) (X W₁ 62 251 ρ 1) (X W₁ 62 251 ρ 2)

/-- The two weight vectors give the same winner at all 7776 profiles. -/
theorem same (ρ : Fin 5 → Perm (Fin 3)) :
    G ρ = win (X W₂ 50 199 ρ 0) (X W₂ 50 199 ρ 1) (X W₂ 50 199 ρ 2) := by
  have h := chk_step (chk_step (chk_step (chk_step (chk_step chk_all (ρ 0)) (ρ 1)) (ρ 2)) (ρ 3)) (ρ 4)
  have h' := eq_of_beq h
  simpa [G, X, Fin.sum_univ_five, W₁, W₂] using h'

theorem win_spec (f : Fin 3 → ℕ) : (∀ b, f b ≤ f (win (f 0) (f 1) (f 2))) ∧
    ∀ b, b < win (f 0) (f 1) (f 2) → f b < f (win (f 0) (f 1) (f 2)) := by
  generalize h0 : f 0 = x
  generalize h1 : f 1 = y
  generalize h2 : f 2 = z
  have H : ∀ a : Fin 3, f a = (![x, y, z] : Fin 3 → ℕ) a := by
    intro a; fin_cases a
    · exact h0
    · exact h1
    · exact h2
  simp only [H, Fin.forall_fin_succ, win]
  split_ifs <;> simp <;> omega

/-! ### All n = 5 + m voters: the extra voters are dummies of weight 0 -/
variable {m : ℕ}

def g (m : ℕ) (π : Fin (5 + m) → Perm (Fin 3)) : Fin 3 := G fun i => π (Fin.castAdd m i)

noncomputable def ext (m : ℕ) (W : Fin 5 → ℕ) : Fin (5 + m) → ℝ := Fin.append (fun i => (W i : ℝ)) (fun _ => 0)

theorem score_ext (W : Fin 5 → ℕ) (p q : ℕ) (hq : 0 < q) (π : Fin (5 + m) → Perm (Fin 3)) (a : Fin 3) :
    score ((p : ℝ) / q) (ext m W) π a = (X W p q (fun i => π (Fin.castAdd m i)) a : ℝ) / q := by
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have hp : ∀ j : Fin 3, (![1, (p : ℝ) / q, 0] : Fin 3 → ℝ) j = (pt p q j : ℝ) / q := by
    intro j; fin_cases j <;> simp [pt, hq']
  unfold score X ext
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, zero_mul, Finset.sum_const_zero, add_zero, hp]
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem realizes_of (W : Fin 5 → ℕ) (p q : ℕ) (hq : 0 < q) (hW : Antitone W) (h0 : W 0 ≠ 0)
    (hG : ∀ ρ, G ρ = win (X W p q ρ 0) (X W p q ρ 1) (X W p q ρ 2)) :
    Realizes (g m) ((p : ℝ) / q) (ext m W) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        have : i ≤ j := by
          rw [Fin.le_def] at hij ⊢; exact hij
        simpa [ext] using hW this
      | right j => simp [ext]
    | right i =>
      induction j using Fin.addCases with
      | left j => exfalso; have := j.2; simp [Fin.le_def] at hij; omega
      | right j => simp [ext]
  · intro i
    induction i using Fin.addCases <;> simp [ext]
  · intro h
    have := congrFun h (Fin.castAdd m 0)
    simp [ext] at this
    exact h0 this
  · intro π
    have hs := win_spec (X W p q fun i => π (Fin.castAdd m i))
    rw [← hG] at hs
    constructor
    · intro b
      rw [score_ext W p q hq, score_ext W p q hq]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hs.1 b) hq'.le
    · intro b hb
      rw [score_ext W p q hq, score_ext W p q hq]
      exact div_lt_div_of_pos_right (by exact_mod_cast hs.2 b hb) hq'

/-! ### Not realizable at s = 1/4 -/
/-- `mk` from the positions of the alternatives 0, 1, 2 -/
def r012 : Perm (Fin 3) := 1
def r021 : Perm (Fin 3) := swap 1 2
def r102 : Perm (Fin 3) := swap 0 1
def r210 : Perm (Fin 3) := swap 0 2
def r120 : Perm (Fin 3) := ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩
def r201 : Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

def prof (ρ : Fin 5 → Perm (Fin 3)) (d : Perm (Fin 3)) : Fin (5 + m) → Perm (Fin 3) := Fin.append ρ fun _ => d

def e₁ : Fin 5 → Perm (Fin 3) := ![r210, r012, r102, r201, r012]
def e₂ : Fin 5 → Perm (Fin 3) := ![r102, r201, r021, r102, r102]
def e₃ : Fin 5 → Perm (Fin 3) := ![r012, r120, r201, r201, r102]
def e₄ : Fin 5 → Perm (Fin 3) := ![r012, r102, r210, r201, r012]

theorem g_prof (ρ d) : g m (prof ρ d) = G ρ := by simp [g, prof]

theorem G_e : G e₁ = 1 ∧ G e₂ = 1 ∧ G e₃ = 1 ∧ G e₄ = 1 := by decide +kernel

theorem cancel5 (i : Fin 5) :
    3 * ((![1, 1/4, 0] : Fin 3 → ℚ) (e₁ i 1) - (![1, 1/4, 0] : Fin 3 → ℚ) (e₁ i 0))
    + 2 * ((![1, 1/4, 0] : Fin 3 → ℚ) (e₂ i 1) - (![1, 1/4, 0] : Fin 3 → ℚ) (e₂ i 0))
    + 2 * ((![1, 1/4, 0] : Fin 3 → ℚ) (e₃ i 1) - (![1, 1/4, 0] : Fin 3 → ℚ) (e₃ i 0))
    + ((![1, 1/4, 0] : Fin 3 → ℚ) (e₄ i 1) - (![1, 1/4, 0] : Fin 3 → ℚ) (e₄ i 0)) = 0 := by
  revert i; decide +kernel

theorem cancel0 :
    3 * ((![1, 1/4, 0] : Fin 3 → ℚ) (r210 1) - (![1, 1/4, 0] : Fin 3 → ℚ) (r210 0))
    + 2 * ((![1, 1/4, 0] : Fin 3 → ℚ) (r120 1) - (![1, 1/4, 0] : Fin 3 → ℚ) (r120 0))
    + 2 * ((![1, 1/4, 0] : Fin 3 → ℚ) (r021 1) - (![1, 1/4, 0] : Fin 3 → ℚ) (r021 0))
    + ((![1, 1/4, 0] : Fin 3 → ℚ) (r012 1) - (![1, 1/4, 0] : Fin 3 → ℚ) (r012 0)) = 0 := by
  decide +kernel

theorem castv (j : Fin 3) : (![1, 1/4, 0] : Fin 3 → ℝ) j = (((![1, 1/4, 0] : Fin 3 → ℚ) j : ℚ) : ℝ) := by
  fin_cases j <;> simp

/-- No nonzero or other condition on `w` is needed: no real weights at all realize the game at 1/4. -/
theorem not_quarter (w : Fin (5 + m) → ℝ) : ¬ ∀ π, IsWinner (1/4) w π (g m π) := by
  intro h
  have k : ∀ ρ d, G ρ = 1 → 0 < score (1/4) w (prof (m := m) ρ d) 1 - score (1/4) w (prof (m := m) ρ d) 0 := by
    intro ρ d hρ
    have := (h (prof ρ d)).2 0 (by rw [g_prof, hρ]; decide)
    rw [g_prof, hρ] at this
    linarith
  have h1 := k e₁ r210 G_e.1
  have h2 := k e₂ r120 G_e.2.1
  have h3 := k e₃ r021 G_e.2.2.1
  have h4 := k e₄ r012 G_e.2.2.2
  have hz : 3 * (score (1/4) w (prof (m := m) e₁ r210) 1 - score (1/4) w (prof (m := m) e₁ r210) 0)
      + 2 * (score (1/4) w (prof (m := m) e₂ r120) 1 - score (1/4) w (prof (m := m) e₂ r120) 0)
      + 2 * (score (1/4) w (prof (m := m) e₃ r021) 1 - score (1/4) w (prof (m := m) e₃ r021) 0)
      + (score (1/4) w (prof (m := m) e₄ r012) 1 - score (1/4) w (prof (m := m) e₄ r012) 0) = 0 := by
    unfold score
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [castv]
    induction i using Fin.addCases with
    | left i =>
      have c := congrArg (fun x : ℚ => (x : ℝ)) (cancel5 i)
      simp only [prof, Fin.append_left]
      push_cast at c ⊢
      linear_combination w (Fin.castAdd m i) * c
    | right i =>
      have c := congrArg (fun x : ℚ => (x : ℝ)) cancel0
      simp only [prof, Fin.append_right]
      push_cast at c ⊢
      linear_combination w (Fin.natAdd 5 i) * c
  linarith

/-- For every number n ≥ 5 of voters some game g is realizable at 62/251 and at 50/199 but not at 1/4
in between; so S_g is not connected. -/
theorem not_connected (n : ℕ) (hn : 5 ≤ n) : ∃ g : (Fin n → Perm (Fin 3)) → Fin 3,
    (62/251 : ℝ) ∈ S g ∧ (50/199 : ℝ) ∈ S g ∧ (1/4 : ℝ) ∉ S g ∧ ¬ IsPreconnected (S g) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have a : (62/251 : ℝ) ∈ S (g m) := ⟨by norm_num, by norm_num, ext m W₁, by
    have := realizes_of (m := m) W₁ 62 251 (by norm_num) (by decide) (by decide) fun ρ => rfl
    exact_mod_cast this⟩
  have b : (50/199 : ℝ) ∈ S (g m) := ⟨by norm_num, by norm_num, ext m W₂, by
    have := realizes_of (m := m) W₂ 50 199 (by norm_num) (by decide) (by decide) same
    exact_mod_cast this⟩
  have c : (1/4 : ℝ) ∉ S (g m) := by
    rintro ⟨_, _, w, hw⟩
    exact not_quarter w hw.2.2.2
  refine ⟨g m, a, b, c, fun hc => c ?_⟩
  exact hc.ordConnected.out a b ⟨by norm_num, by norm_num⟩

end Committee

#print axioms Committee.not_connected
