import Mathlib

/-! Algebra for the four-candidate certificate and the fixed-electorate proof.
Candidate labels A, B, C, D are encoded by 0, 1, 2, 3. -/

namespace OnlineVotingDistortion

def P (s : ℝ) : ℝ := s^4 - s^3 - 2*s^2 - s - 5
def Q (x : ℝ) : ℝ := x^4 + 2*x^3 - 8*x^2 - 26*x - 97

theorem changeOfVariable (s : ℝ) : Q (2*s-1) = 16 * P s := by
  unfold Q P
  ring

noncomputable def lo : ℝ := 376789470027 / 100000000000
noncomputable def hi : ℝ := 376789470028 / 100000000000

private theorem signs : Q lo < 0 ∧ 0 < Q hi := by norm_num [Q, lo, hi]

private theorem aboveThree {x : ℝ} (hx : 0 < x) (hr : Q x = 0) : 3 < x := by
  by_contra! h
  have h₂ : x^2 ≤ 3*x := by nlinarith [mul_nonneg hx.le (sub_nonneg.mpr h)]
  have h₃ : x^3 ≤ 3*x^2 := by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h)]
  have h₄ : x^4 ≤ 9*x^2 := by nlinarith [mul_le_mul_of_nonneg_right h₂ (sq_nonneg x)]
  unfold Q at hr
  linarith

private theorem increasing {x y : ℝ} (hx : 3 ≤ x) (hxy : x < y) : Q x < Q y := by
  have shift (a : ℝ) :
      Q a = (a-3)^4 + 14*(a-3)^3 + 64*(a-3)^2 + 88*(a-3) - 112 := by
    unfold Q
    ring
  rw [shift x, shift y]
  have ha : 0 ≤ x-3 := by linarith
  have hab : x-3 < y-3 := by linarith
  gcongr

theorem rootEnclosure {x : ℝ} (hx : 0 < x) (hr : Q x = 0) :
    lo < x ∧ x < hi := by
  have hx₃ := aboveThree hx hr
  constructor
  · by_contra! h
    rcases h.lt_or_eq with h | rfl
    · linarith [increasing hx₃.le h, signs.1]
    · linarith [signs.1]
  · by_contra! h
    rcases h.lt_or_eq with h | rfl
    · linarith [increasing (x := hi) (by norm_num [hi]) h, signs.2]
    · linarith [signs.2]

theorem uniquePositiveRoot : ∃! x : ℝ, 0 < x ∧ Q x = 0 := by
  have hc : Continuous Q := by unfold Q; fun_prop
  obtain ⟨x, hx, hr⟩ := intermediate_value_Icc (by norm_num [lo, hi] : lo ≤ hi)
    hc.continuousOn (show (0 : ℝ) ∈ Set.Icc (Q lo) (Q hi) from ⟨signs.1.le, signs.2.le⟩)
  have xpos : 0 < x := lt_of_lt_of_le (by norm_num [lo]) hx.1
  refine ⟨x, ⟨xpos, hr⟩, ?_⟩
  rintro y ⟨hy, hq⟩
  rcases lt_trichotomy x y with h | h | h
  · linarith [increasing (aboveThree xpos hr).le h]
  · exact h.symm
  · linarith [increasing (aboveThree hy hq).le h]

theorem witness42 : Real.sqrt 13 < (109 : ℝ)/29 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num)]

theorem rootComparisons {x : ℝ} (hx : 0 < x) (hr : Q x = 0) :
    Real.sqrt 13 < x ∧ x < 2 + Real.sqrt 5 := by
  obtain ⟨hl, hu⟩ := rootEnclosure hx hr
  have h₁ : (109 : ℝ)/29 < lo := by norm_num [lo]
  have h₂ : hi < 4 := by norm_num [hi]
  constructor
  · linarith [witness42]
  · have h : (2 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    linarith

/-! Compute each column from its two ballots. The height minimum includes the
candidate itself, as does the maximum over ranked pairs. -/
private def triples : List (List Nat) :=
  [[0,1,2], [0,2,1], [1,0,2], [1,2,0], [2,0,1], [2,1,0]]

private def triple (i : Fin 6) := triples.getD i.val []
private def ballot (i : Fin 6) (j : Fin 4) := (triple i).insertIdx j.val 3
private def suffix (p : List Nat) (w : Nat) := p.dropWhile (· != w)

private structure Score where
  f : ℤ
  d : ℤ

private def score (p h : List Nat) (w : Nat) : Score := Id.run do
  let height := fun a => h.getD a 0
  let f := ((suffix p w).map height).min?.getD 0
  let drops := p.flatMap fun a => (suffix p a).map fun b => height a - height b
  return ⟨f, drops.max?.getD 0⟩

private structure Column where
  a : Score
  b : Score
  c : Score
  d : Score
  q : ℤ

private def column (i : Fin 6) (j k : Fin 4) : Column :=
  let l := ballot i j
  let r := ballot i k
  ⟨score l [2,1,1,0] 0, score l [1,1,0,1] 3, score r [1,1,1,0] 2,
   score r [1,0,1,1] 3, if (triple i).idxOf 0 < (triple i).idxOf 1 then 1 else -1⟩

private def margin (z : Score) (s : ℝ) : ℝ := z.f - (s-1)*z.d
private def dual (z : Column) (s : ℝ) : ℝ :=
  margin z.a s + s*margin z.b s + s^2*margin z.c s + s^3*margin z.d s + (3+s+s^2)*z.q

private structure Cubic where
  c₀ : ℤ
  c₁ : ℤ
  c₂ : ℤ
  c₃ : ℤ

private def reduced (z : Column) : Cubic :=
  ⟨z.a.f + z.a.d + 3*z.q - 5*z.d.d,
   z.b.f + z.b.d - z.a.d + z.q - z.d.d,
   z.c.f + z.c.d - z.b.d + z.q - 2*z.d.d,
   z.d.f + z.d.d - z.c.d - z.d.d⟩

private def eval (c : Cubic) (s : ℝ) : ℝ := c.c₀ + c.c₁*s + c.c₂*s^2 + c.c₃*s^3

private theorem reduceAtRoot (z : Column) {s : ℝ} (hs : P s = 0) :
    dual z s = eval (reduced z) s := by
  unfold dual margin eval reduced
  push_cast
  unfold P at hs
  linear_combination -(z.d.d : ℝ) * hs

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem coefficients : ∀ (i : Fin 6) (j k : Fin 4),
    let c := reduced (column i j k)
    c.c₀ ≤ 0 ∧ c.c₁ ≤ 0 ∧ c.c₂ ≤ 0 ∧ c.c₃ ≤ 0 := by decide

/-- The weighted sum of the four score margins and the opening majority term
is nonpositive for every paired insertion in every three-candidate order. -/
def exceptionalValue (s : ℝ) (i : Fin 6) (j k : Fin 4) : ℝ := dual (column i j k) s

theorem quarticDual (s : ℝ) (hs : 0 ≤ s) (hr : P s = 0)
    (i : Fin 6) (j k : Fin 4) : exceptionalValue s i j k ≤ 0 := by
  rw [exceptionalValue, reduceAtRoot _ hr]
  obtain ⟨h₀, h₁, h₂, h₃⟩ := coefficients i j k
  unfold eval
  exact add_nonpos (add_nonpos (add_nonpos (by exact_mod_cast h₀)
    (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h₁) hs))
    (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h₂) (sq_nonneg s)))
    (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h₃) (pow_nonneg hs 3))

/-- The limiting five-row electorate equalizes all four terminal margins. -/
theorem balancedMargins {s : ℝ} (hs : 0 < s) (hr : P s = 0) :
    let b := (5-2*s)/(2*s)
    let d := (3-s)/2
    let e := 1-(s-1)^2/2
    let a := 1/2-b-d-e
    3/2-b = (s-1)*(1+b) ∧ 1-a = (s-1)*(1-d-e) ∧
    1-e = (s-1)*(1-d) ∧ 1-d = (s-1)/2 := by
  dsimp only
  unfold P at hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    nlinarith
  · ring
  · ring

/-! Block survival, expected cost, and the finite examples. -/
noncomputable def survival : ℕ → ℝ
  | 0 => 1
  | j+1 => survival j - (survival j)^2/2

theorem survivalBound (j : ℕ) : 0 ≤ survival j ∧ survival j ≤ 2/((j : ℝ)+2) := by
  induction j with
  | zero => norm_num [survival]
  | succ j ih =>
    let t : ℝ := 2/((j : ℝ)+2)
    have hj : 0 ≤ (j : ℝ) := by positivity
    have ht : t ≤ 1 := by dsimp [t]; apply (div_le_iff₀ (by positivity)).2; linarith
    have hsub : 0 ≤ t - survival j := sub_nonneg.mpr ih.2
    have hmono : survival j - (survival j)^2/2 ≤ t-t^2/2 := by
      nlinarith [mul_nonneg hsub (show 0 ≤ 2-t-survival j by linarith)]
    have hstep : t-t^2/2 ≤ 2/((j : ℝ)+3) := by
      dsimp [t]
      field_simp
      nlinarith
    rw [survival, Nat.cast_succ]
    constructor
    · nlinarith [mul_nonneg ih.1 (show 0 ≤ 1-survival j by linarith)]
    · rw [show (j : ℝ)+1+2 = j+3 by ring]
      exact hmono.trans hstep

theorem dictatorshipRatio {n : ℝ} (hn : 0 < n) : 1 + 2*(n-1)/n = 3-2/n := by
  field_simp
  ring

/-- Successive increments of the fixed-electorate value telescope from n = 1. -/
theorem electorateTelescope (m : ℕ) :
    1 + (∑ k ∈ Finset.range m, (2 : ℝ) / ((k+1 : ℝ)*(k+2 : ℝ))) =
      3-2/((m : ℝ)+1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, Nat.cast_succ]
    have hm : (0 : ℝ) ≤ m := by positivity
    field_simp
    ring

theorem pairLoss {n η : ℝ} (hn : 0 < n) :
    (3*n - 2*(1 + n*(n-1)/2*η))/n = 3-2/n-(n-1)*η := by
  field_simp
  ring

theorem witnessThree : 3 - (2:ℚ)/3 * (1 + 2/13 + 1/16) = 683/312 := by norm_num
theorem witnessFive : 3 - (2:ℚ)/5 * (1 + 10/64) = 203/80 ∧ (5:ℚ)/2 < 203/80 := by norm_num

#print axioms changeOfVariable
#print axioms uniquePositiveRoot
#print axioms rootEnclosure
#print axioms rootComparisons
#print axioms witness42
#print axioms quarticDual
#print axioms balancedMargins
#print axioms survivalBound
#print axioms electorateTelescope
#print axioms dictatorshipRatio
#print axioms pairLoss
#print axioms witnessThree
#print axioms witnessFive

end OnlineVotingDistortion
