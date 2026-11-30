import OMAStatements.S_arxiv_2011_07244
import Mathlib

/-! The spectral Blaschke–Lebesgue comparison for the first Dirichlet
p-eigenvalue and reciprocal inradius of every unit-width planar body. -/

namespace BlaschkeLebesgue.GroundStateExistence
end BlaschkeLebesgue.GroundStateExistence

section

open Set

namespace BlaschkeLebesgue.AngularTiling

def Dihedral (c L x y : ℝ) : Prop :=
  ∃ k : ℤ, y = x + k*(2*L) ∨ y = 2*c-x+k*(2*L)

theorem dihedral_refl (c L x : ℝ) : Dihedral c L x x :=
  ⟨0, Or.inl (by simp)⟩

theorem dihedral_symm {c L x y : ℝ} (h : Dihedral c L x y) : Dihedral c L y x := by
  obtain ⟨k, h | h⟩ := h
  · exact ⟨-k, Or.inl (by rw [h, Int.cast_neg]; ring)⟩
  · exact ⟨k, Or.inr (by rw [h]; ring)⟩

theorem dihedral_trans {c L x y z : ℝ} (h : Dihedral c L x y) (h' : Dihedral c L y z) :
    Dihedral c L x z := by
  obtain ⟨j, hj | hj⟩ := h <;> obtain ⟨k, hk | hk⟩ := h'
  · exact ⟨j+k, Or.inl (by rw [hk, hj, Int.cast_add]; ring)⟩
  · exact ⟨k-j, Or.inr (by rw [hk, hj, Int.cast_sub]; ring)⟩
  · exact ⟨j+k, Or.inr (by rw [hk, hj, Int.cast_add]; ring)⟩
  · exact ⟨k-j, Or.inl (by rw [hk, hj, Int.cast_sub]; ring)⟩

structure Certificate (n : ℕ) (T c L : ℝ) where
  actual : Fin (n+1) → ℝ
  reference : Fin (n+1) → ℝ
  assign : Equiv.Perm (Fin n)
  actual_mono : Monotone actual
  reference_mono : Monotone reference
  actual_zero : actual 0 = 0
  reference_zero : reference 0 = 0
  actual_end : actual (Fin.last n) = T
  reference_end : reference (Fin.last n) = T
  length_eq : ∀ i, reference (assign i).succ - reference (assign i).castSucc =
    actual i.succ - actual i.castSucc
  mark : Fin (n+1) → ℝ
  collapsed : ∀ i : Fin n, actual i.castSucc = actual i.succ → mark i.castSucc = mark i.succ
  periodicMark : mark 0 = mark (Fin.last n)
  leftOrbit : ∀ i, Dihedral c L (reference (assign i).castSucc) (c + mark i.castSucc)
  rightOrbit : ∀ i, Dihedral c L (reference (assign i).succ) (c + mark i.succ)

namespace Certificate

variable {n : ℕ} {T c L : ℝ} (A : Certificate n T c L)

def move (i : Fin n) (x : ℝ) : ℝ := x + (A.reference (A.assign i).castSucc - A.actual i.castSucc)

theorem move_left (i : Fin n) : A.move i (A.actual i.castSucc) = A.reference (A.assign i).castSucc := by
  dsimp [move]; ring

theorem move_right (i : Fin n) : A.move i (A.actual i.succ) = A.reference (A.assign i).succ := by
  dsimp [move]; linarith [A.length_eq i]

theorem eq_mark {i j : Fin (n+1)} (h : A.actual i = A.actual j) : A.mark i = A.mark j := by
  suffices ha : ∀ j : Fin (n+1), ∀ i ≤ j, A.actual i = A.actual j → A.mark i = A.mark j by
    rcases le_total i j with hij | hji
    · exact ha _ _ hij h
    · exact (ha _ _ hji h.symm).symm
  intro t
  induction t using Fin.induction with
  | zero =>
    intro s hs _
    rw [show s = 0 by exact le_antisymm hs (Fin.zero_le _)]
  | succ k ih =>
    intro s hs he
    by_cases hsk : s = k.succ
    · rw [hsk]
    have hsk' : s ≤ k.castSucc := by
      have hlt := lt_of_le_of_ne hs hsk
      change s.val < k.val + 1 at hlt
      change s.val ≤ k.val
      omega
    have hmid := A.actual_mono hsk'
    have hk := A.actual_mono (Fin.castSucc_le_succ k)
    exact (ih s hsk' (by linarith)).trans (A.collapsed k (by linarith))

private theorem seam_ordered {i j : Fin n} (hij : i < j) {x : ℝ}
    (hi : x ∈ Icc (A.actual i.castSucc) (A.actual i.succ))
    (hj : x ∈ Icc (A.actual j.castSucc) (A.actual j.succ)) :
    Dihedral c L (A.move i x) (A.move j x) := by
  have hmid := A.actual_mono (show i.succ ≤ j.castSucc from Nat.succ_le_of_lt hij)
  have he : x = A.actual i.succ := by linarith [hi.2,hj.1]
  have he' : x = A.actual j.castSucc := by linarith [hi.2,hj.1]
  have hmark := A.eq_mark (he.symm.trans he')
  have h1 := A.rightOrbit i
  rw [← A.move_right, ← he, hmark] at h1
  have h2 := A.leftOrbit j
  rw [← A.move_left, ← he'] at h2
  exact dihedral_trans h1 (dihedral_symm h2)

private theorem seam_wrap {i j : Fin n}
    (hi : (0:ℝ) ∈ Icc (A.actual i.castSucc) (A.actual i.succ))
    (hj : T ∈ Icc (A.actual j.castSucc) (A.actual j.succ)) :
    Dihedral c L (A.move i 0) (A.move j T) := by
  have hleft := A.actual_mono (Fin.zero_le i.castSucc)
  have hright := A.actual_mono (Fin.le_last j.succ)
  rw [A.actual_zero] at hleft
  rw [A.actual_end] at hright
  have hi' := le_antisymm hi.1 hleft
  have hj' := le_antisymm hright hj.2
  have hmark := (A.eq_mark (hi'.trans A.actual_zero.symm)).trans
    (A.periodicMark.trans (A.eq_mark (A.actual_end.trans hj'.symm)))
  have h1 := A.leftOrbit i
  rw [← A.move_left, hi', hmark] at h1
  have h2 := A.rightOrbit j
  rw [← A.move_right, hj'] at h2
  exact dihedral_trans h1 (dihedral_symm h2)

theorem seam {i j : Fin n} {x y : ℝ}
    (hi : x ∈ Icc (A.actual i.castSucc) (A.actual i.succ))
    (hj : y ∈ Icc (A.actual j.castSucc) (A.actual j.succ))
    (h : x = y ∨ x = 0 ∧ y = T ∨ x = T ∧ y = 0) :
    Dihedral c L (A.move i x) (A.move j y) := by
  rcases h with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rcases lt_trichotomy i j with hij | rfl | hji
    · exact A.seam_ordered hij hi hj
    · exact dihedral_refl ..
    · exact dihedral_symm (A.seam_ordered hji hj hi)
  · exact A.seam_wrap hi hj
  · exact dihedral_symm (A.seam_wrap hj hi)

theorem cut_cover (f : Fin (n+1) → ℝ) (hspan : f 0 < f (Fin.last n)) {x : ℝ}
    (hx : x ∈ Icc (f 0) (f (Fin.last n))) :
    ∃ i : Fin n, f i.castSucc < f i.succ ∧ x ∈ Icc (f i.castSucc) (f i.succ) := by
  have right (j : Fin (n+1)) : f 0 ≤ x → x < f j →
      ∃ i : Fin n, f i.castSucc ≤ x ∧ x < f i.succ := by
    induction j using Fin.induction with
    | zero => intro h h'; exact False.elim (not_lt_of_ge h h')
    | succ j ih =>
      intro h h'
      by_cases hmid : f j.castSucc ≤ x
      · exact ⟨j, hmid, h'⟩
      · exact ih h (lt_of_not_ge hmid)
  have left (j : Fin (n+1)) : f 0 < x → x ≤ f j →
      ∃ i : Fin n, f i.castSucc < x ∧ x ≤ f i.succ := by
    induction j using Fin.induction with
    | zero => intro h h'; exact False.elim (not_le_of_gt h h')
    | succ j ih =>
      intro h h'
      by_cases hmid : x ≤ f j.castSucc
      · exact ih h hmid
      · exact ⟨j, lt_of_not_ge hmid, h'⟩
  rcases hx.2.lt_or_eq with h | he
  · obtain ⟨i,hi,hj⟩ := right _ hx.1 h
    exact ⟨i, hi.trans_lt hj, hi, hj.le⟩
  · obtain ⟨i,hi,hj⟩ := left _ (hspan.trans_eq he.symm) hx.2
    exact ⟨i, hi.trans_le hj, hi.le, hj⟩

theorem actual_cover (hT : 0 < T) {x : ℝ} (hx : x ∈ Icc 0 T) :
    ∃ i : Fin n, A.actual i.castSucc < A.actual i.succ ∧
      x ∈ Icc (A.actual i.castSucc) (A.actual i.succ) := by
  apply cut_cover
  · simpa only [A.actual_zero,A.actual_end] using hT
  · simpa only [A.actual_zero,A.actual_end] using hx

theorem reference_cover (hT : 0 < T) {x : ℝ} (hx : x ∈ Icc 0 T) :
    ∃ i : Fin n, A.reference (A.assign i).castSucc < A.reference (A.assign i).succ ∧
      x ∈ Icc (A.reference (A.assign i).castSucc) (A.reference (A.assign i).succ) := by
  obtain ⟨j,hj,hx'⟩ := cut_cover A.reference
    (by simpa only [A.reference_zero,A.reference_end] using hT)
    (by simpa only [A.reference_zero,A.reference_end] using hx)
  exact ⟨A.assign.symm j, by simpa using hj, by simpa using hx'⟩

theorem open_disjoint (f : Fin (n+1) → ℝ) (hf : Monotone f) {i j : Fin n} (hij : i ≠ j) :
    Disjoint (Ioo (f i.castSucc) (f i.succ)) (Ioo (f j.castSucc) (f j.succ)) := by
  rw [Set.disjoint_left]
  intro x hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · have := hf (show i.succ ≤ j.castSucc from Nat.succ_le_of_lt h)
    linarith [hi.2,hj.1]
  · have := hf (show j.succ ≤ i.castSucc from Nat.succ_le_of_lt h)
    linarith [hi.1,hj.2]

end Certificate

end BlaschkeLebesgue.AngularTiling

end

section

open Set

namespace BlaschkeLebesgue.AngularTiling

noncomputable section

private def refCut (s l h : ℝ) : Fin 16 → ℝ :=
  ![0, s, s+l, s+l+h,
    s+l+2*h, s+2*l+2*h, 2*s+2*l+2*h, 2*s+3*l+2*h,
    2*s+3*l+3*h, 2*s+3*l+4*h, 2*s+4*l+4*h, 3*s+4*l+4*h,
    3*s+5*l+4*h, 3*s+5*l+5*h, 3*s+5*l+6*h, 3*s+6*l+6*h]

private def cut (long : Bool) (s l h : ℝ) : Fin 16 → ℝ :=
  if long then
    ![0, s, 2*s, 2*s+l,
    2*s+l+h, 2*s+l+2*h, 2*s+2*l+2*h, 2*s+3*l+2*h,
    2*s+4*l+2*h, 3*s+4*l+2*h, 3*s+5*l+2*h, 3*s+5*l+3*h,
    3*s+5*l+4*h, 3*s+5*l+5*h, 3*s+5*l+6*h, 3*s+6*l+6*h]
  else
    ![0, s, 2*s, 2*s+l,
    2*s+2*l, 3*s+2*l, 3*s+3*l, 3*s+3*l+h,
    3*s+3*l+2*h, 3*s+3*l+3*h, 3*s+3*l+4*h, 3*s+4*l+4*h,
    3*s+5*l+4*h, 3*s+5*l+5*h, 3*s+5*l+6*h, 3*s+6*l+6*h]

private def order (long : Bool) : Fin 15 → Fin 15 :=
  if long then ![0, 5, 1, 2, 3, 4, 6, 9, 10, 11, 7, 8, 12, 13, 14]
  else ![0, 5, 1, 4, 10, 6, 2, 3, 7, 8, 9, 11, 12, 13, 14]

private def permutation (long : Bool) : Equiv.Perm (Fin 15) :=
  Equiv.ofBijective (order long) (by cases long <;> decide)

private def refMark (a b d : ℝ) : Fin 16 → ℝ :=
  ![a, a, a+d, a+b, a+d, a, a, a+d,
    a+b, a+d, a, a, a+d, a+b, a+d, a]

private def mark (long : Bool) (a b d : ℝ) : Fin 16 → ℝ :=
  if long then ![a, a, a, a+d, a+b, a+d, a, a+d,
    a, a, a+d, a+b, a+d, a+b, a+d, a]
  else ![a, a, a, a+d, a, a, a+d, a+b,
    a+d, a+b, a+d, a, a+d, a+b, a+d, a]

private theorem ref_mono {s l h : ℝ} (hs : 0 ≤ s) (hl : 0 ≤ l) (hh : 0 ≤ h) :
    Monotone (refCut s l h) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  fin_cases i <;> norm_num [refCut, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] <;> linarith

private theorem cut_mono (long : Bool) {s l h : ℝ} (hs : 0 ≤ s) (hl : 0 ≤ l) (hh : 0 ≤ h) :
    Monotone (cut long s l h) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  cases long <;> fin_cases i <;> norm_num [cut, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] <;> linarith

private theorem ref_orbit (a b d : ℝ) (i : Fin 16) :
    Dihedral a (a+b) (refCut (2*a) d (b-d) i) (a + refMark a b d i) := by
  apply dihedral_symm
  fin_cases i
  · exact ⟨0, Or.inr (by norm_num [refCut, refMark]; ring)⟩
  · exact ⟨0, Or.inl (by norm_num [refCut, refMark]; ring)⟩
  · exact ⟨0, Or.inl (by norm_num [refCut, refMark]; ring)⟩
  · exact ⟨0, Or.inl (by norm_num [refCut, refMark]; ring)⟩
  · exact ⟨1, Or.inr (by norm_num [refCut, refMark]; ring)⟩
  · exact ⟨1, Or.inr (by norm_num [refCut, refMark]; ring)⟩
  · exact ⟨1, Or.inl (by norm_num [refCut, refMark]; ring)⟩
  · exact ⟨1, Or.inl (by norm_num [refCut, refMark]; ring)⟩
  · exact ⟨1, Or.inl (by norm_num [refCut, refMark]; ring)⟩
  · exact ⟨2, Or.inr (by norm_num [refCut, refMark]; ring)⟩
  · exact ⟨2, Or.inr (by norm_num [refCut, refMark]; ring)⟩
  · exact ⟨2, Or.inl (by norm_num [refCut, refMark]; ring)⟩
  · exact ⟨2, Or.inl (by norm_num [refCut, refMark]; ring)⟩
  · exact ⟨2, Or.inl (by norm_num [refCut, refMark]; ring)⟩
  · exact ⟨3, Or.inr (by norm_num [refCut, refMark]; ring)⟩
  · exact ⟨3, Or.inr (by norm_num [refCut, refMark]; ring)⟩

private def certificate (long : Bool) {a b d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hdb : d ≤ b) :
    Certificate 15 (6*(a+b)) a (a+b) where
  actual := cut long (2*a) d (b-d)
  reference := refCut (2*a) d (b-d)
  assign := permutation long
  actual_mono := cut_mono _ (by linarith) hd (by linarith)
  reference_mono := ref_mono (by linarith) hd (by linarith)
  actual_zero := by cases long <;> rfl
  reference_zero := rfl
  actual_end := by cases long <;> norm_num [cut, Fin.last] <;> ring
  reference_end := by norm_num [refCut, Fin.last]; ring
  length_eq := by
    intro i
    cases long <;> fin_cases i <;>
      norm_num [cut, refCut, permutation, order, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE] <;> ring
  mark := mark long a b d
  collapsed := by
    intro i
    cases long <;> fin_cases i <;> norm_num [cut, mark, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE] <;> intro he <;> linarith
  periodicMark := by cases long <;> rfl
  leftOrbit := by
    intro i
    have hm : refMark a b d (permutation long i).castSucc = mark long a b d i.castSucc := by
      cases long <;> fin_cases i <;> rfl
    simpa only [hm] using ref_orbit a b d (permutation long i).castSucc
  rightOrbit := by
    intro i
    have hm : refMark a b d (permutation long i).succ = mark long a b d i.succ := by
      cases long <;> fin_cases i <;> rfl
    simpa only [hm] using ref_orbit a b d (permutation long i).succ

private def capSlot (long : Bool) : Fin 3 → Fin 15 :=
  if long then ![0,1,8] else ![0,1,4]

structure ThreeGapTiling (g₀ g₁ : ℝ) where
  data : Certificate 15 (2*Real.pi) (g₀/2) (Real.pi/3)
  cap : Fin 3 → Fin 15
  actual_left : ∀ k, data.actual (cap k).castSucc = ![0,g₀,g₀+g₁] k
  actual_right : ∀ k, data.actual (cap k).succ = ![0,g₀,g₀+g₁] k + g₀
  reference_left : ∀ k, data.reference (data.assign (cap k)).castSucc = (k.val : ℝ)*(2*Real.pi/3)
  reference_right : ∀ k, data.reference (data.assign (cap k)).succ = (k.val : ℝ)*(2*Real.pi/3)+g₀

private def changeParameters {n : ℕ} {T c L T' L' : ℝ} (A : Certificate n T c L)
    (hT : T = T') (hL : L = L') : Certificate n T' c L' where
  actual := A.actual
  reference := A.reference
  assign := A.assign
  actual_mono := A.actual_mono
  reference_mono := A.reference_mono
  actual_zero := A.actual_zero
  reference_zero := A.reference_zero
  actual_end := A.actual_end.trans hT
  reference_end := A.reference_end.trans hT
  length_eq := A.length_eq
  mark := A.mark
  collapsed := A.collapsed
  periodicMark := A.periodicMark
  leftOrbit i := hL ▸ A.leftOrbit i
  rightOrbit i := hL ▸ A.rightOrbit i

private theorem make_tiling (long : Bool) {g₀ g₁ b d : ℝ} (hg₀ : 0 ≤ g₀) (hd : 0 ≤ d)
    (hdb : d ≤ b) (hb : b = Real.pi/3-g₀/2)
    (hgap : g₁-g₀ = (if long then 2*b else 0) + 2*d) : Nonempty (ThreeGapTiling g₀ g₁) := by
  let A := certificate long (a := g₀/2) (by linarith) hd hdb
  let D := changeParameters A (show 6*(g₀/2+b) = 2*Real.pi by linarith)
    (show g₀/2+b = Real.pi/3 by linarith)
  have hslot (k : Fin 3) : D.assign (capSlot long k) = (![0,5,10] : Fin 3 → Fin 15) k := by
    cases long <;> fin_cases k <;> rfl
  refine ⟨⟨D, capSlot long, ?_, ?_, ?_, ?_⟩⟩
  all_goals
    intro k
    try rw [hslot]
    cases long <;> fin_cases k <;>
      norm_num [D, A, changeParameters, certificate, cut, refCut, permutation, order, capSlot,
        Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] at hgap ⊢ <;> linarith

theorem three_gap_certificate {g₀ g₁ g₂ : ℝ} (h₀ : 0 ≤ g₀) (h₀₁ : g₀ ≤ g₁) (h₁₂ : g₁ ≤ g₂)
    (hsum : g₀+g₁+g₂ = 2*Real.pi) : Nonempty (ThreeGapTiling g₀ g₁) := by
  let b := Real.pi/3-g₀/2
  by_cases h : g₁-g₀ ≤ 2*b
  · apply make_tiling false (d := (g₁-g₀)/2) (b := b) h₀ (by linarith) (by linarith) rfl
    norm_num; ring
  · have hδ : (g₁-g₀)/2-b ≤ b := by dsimp [b] at *; linarith
    apply make_tiling true (d := (g₁-g₀)/2-b) (b := b) h₀ (by linarith) hδ rfl
    simp; ring

end

end BlaschkeLebesgue.AngularTiling

end

section

namespace OMA.R_arxiv_2011_07244_R1

open OMA.S_arxiv_2011_07244

def H1 : Prop :=
  ∀ K : Set Plane, IsUnitWidthBody K → ∀ p : ℝ, 1 < p →
    ∃ u : Fin 3 → Plane, (∀ i, ‖u i‖ = 1) ∧
      (∀ i j, i ≠ j → dist (u i) (u j) = Real.sqrt 3) ∧
      let r := inradius K
      firstEigenvalue K p ≤ firstEigenvalue
        (⋃ i : Fin 3, {x : Plane | ∀ c : Plane,
          Metric.closedBall 0 r ⊆ Metric.closedBall c 1 →
          (1 - r) • u i ∈ Metric.closedBall c 1 → x ∈ Metric.closedBall c 1}) p

def H2 : Prop :=
  ∀ r : ℝ, 1 - 1 / Real.sqrt 3 ≤ r → r ≤ 1 / 2 →
    ∀ u : Fin 3 → Plane, (∀ i, ‖u i‖ = 1) →
      (∀ i j, i ≠ j → dist (u i) (u j) = Real.sqrt 3) →
      ∀ v : Fin 3 → Plane, (∀ i j, i ≠ j → dist (v i) (v j) = 1) →
        ∀ p : ℝ, 1 < p → firstEigenvalue
          (⋃ i : Fin 3, {x : Plane | ∀ c : Plane,
            Metric.closedBall 0 r ⊆ Metric.closedBall c 1 →
            (1 - r) • u i ∈ Metric.closedBall c 1 → x ∈ Metric.closedBall c 1}) p
          ≤ firstEigenvalue (reuleaux v) p

open Set Metric

theorem support_range {K : Set Plane} (hK : IsUnitWidthBody K) {u : Plane} (hu : ‖u‖ = 1) :
    ∃ a ∈ K, ∃ b ∈ K, inner ℝ u b - inner ℝ u a = 1 ∧
      ∀ z ∈ K, inner ℝ u a ≤ inner ℝ u z ∧ inner ℝ u z ≤ inner ℝ u b := by
  let S := (fun x : Plane => inner ℝ u x) '' K
  have hc : IsCompact S := hK.1.image (continuous_const.inner continuous_id)
  have hn : S.Nonempty := (hK.2.2.1.mono interior_subset).image _
  obtain ⟨a, ha, hmin⟩ := hc.sInf_mem hn
  obtain ⟨b, hb, hmax⟩ := hc.sSup_mem hn
  refine ⟨a, ha, b, hb, ?_, ?_⟩
  · simpa only [hmin, hmax] using (show sSup S - sInf S = 1 from hK.2.2.2 u hu)
  · intro z hz
    exact ⟨hmin.trans_le (csInf_le hc.bddBelow ⟨z,hz,rfl⟩),
      (le_csSup hc.bddAbove ⟨z,hz,rfl⟩).trans_eq hmax.symm⟩

theorem dist_le_one {K : Set Plane} (hK : IsUnitWidthBody K) {x y : Plane}
    (hx : x ∈ K) (hy : y ∈ K) : dist x y ≤ 1 := by
  by_cases h : x = y
  · simp [h]
  let u := ‖x-y‖⁻¹ • (x-y)
  have hp : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hp.ne']
  obtain ⟨a, ha, b, hb, hab, he⟩ := support_range hK hu
  have heq : inner ℝ u x - inner ℝ u y = ‖x-y‖ := by
    rw [← inner_sub_right, show u = _ from rfl, real_inner_smul_left,
      real_inner_self_eq_norm_sq]; field_simp
  rw [dist_eq_norm]
  linarith [(he x hx).2, (he y hy).1]

theorem mem_of_dist_le_one {K : Set Plane} (hK : IsUnitWidthBody K) {x : Plane}
    (hx : ∀ y ∈ K, dist x y ≤ 1) : x ∈ K := by
  by_contra hn
  obtain ⟨q,hq,hmin⟩ := exists_norm_eq_iInf_of_complete_convex
    (hK.2.2.1.mono interior_subset) hK.1.isComplete hK.2.1 x
  have hp : 0 < ‖x-q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun e => hn (e ▸ hq)))
  let u := ‖x-q‖⁻¹ • (x-q)
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hp.ne']
  obtain ⟨a,ha,b,hb,hab,hr⟩ := support_range hK hu
  have hpq := (norm_eq_iInf_iff_real_inner_le_zero hK.2.1 hq).mp hmin b hb
  have hqb : inner ℝ u b ≤ inner ℝ u q := by
    have : inner ℝ u (b-q) ≤ 0 := by
      rw [show u = _ from rfl, real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hpq
    simpa [inner_sub_right] using this
  have hxq : inner ℝ u x - inner ℝ u q = ‖x-q‖ := by
    rw [← inner_sub_right, show u = _ from rfl, real_inner_smul_left,
      real_inner_self_eq_norm_sq]; field_simp
  have hxa := real_inner_le_norm u (x-a)
  rw [hu, one_mul, inner_sub_right, ← dist_eq_norm] at hxa
  linarith [hx a ha]

theorem admissible_radius_le_half {K : Set Plane} (hK : IsUnitWidthBody K)
    {r : ℝ} (hr : 0 ≤ r) {c : Plane} (hc : closedBall c r ⊆ K) : r ≤ 1 / 2 := by
  let e : Plane := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hA : c + r • e ∈ closedBall c r := by
    simp [Metric.mem_closedBall, norm_smul, he, Real.norm_eq_abs, abs_of_nonneg hr]
  have hB : c - r • e ∈ closedBall c r := by
    simp [Metric.mem_closedBall, norm_smul, he, Real.norm_eq_abs, abs_of_nonneg hr]
  have hab := dist_le_one hK (hc hA) (hc hB)
  rw [dist_eq_norm, show c + r • e - (c - r • e) = (2*r) • e by module,
    norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hab
  linarith

theorem inradius_le_half {K : Set Plane} (hK : IsUnitWidthBody K) : inradius K ≤ 1 / 2 := by
  obtain ⟨x,hx⟩ := hK.2.2.1.mono interior_subset
  apply csSup_le
  · exact ⟨0, le_rfl, x, by simpa using hx⟩
  · rintro r ⟨hr,c,hc⟩
    exact admissible_radius_le_half hK hr hc

theorem ball_complement {K : Set Plane} (hK : IsUnitWidthBody K) {c : Plane} {R : ℝ}
    (hc : ∀ y ∈ K, dist c y ≤ R) : closedBall c (1-R) ⊆ K := by
  intro x hx
  apply mem_of_dist_le_one hK
  intro y hy
  have hxc : dist x c ≤ 1-R := hx
  linarith [dist_triangle x c y, hc y hy]

theorem norm_sub_square (x y : Plane) :
    ‖x-y‖^2 = ‖x‖^2 + ‖y‖^2 - 2*inner ℝ x y := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_right, inner_sub_left, inner_sub_left,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm y x]
  ring

theorem jung_norm_bound {z : Plane} (hz : 3 * ‖z‖^2 ≤ 1) : ‖z‖ ≤ 1/Real.sqrt 3 := by
  have hs : 0 < Real.sqrt 3 := by positivity
  have he : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  apply (le_div_iff₀ hs).2
  have hh : (‖z‖ * Real.sqrt 3)^2 ≤ 1 := by rwa [mul_pow, he, mul_comm]
  nlinarith [sq_nonneg (‖z‖ * Real.sqrt 3 - 1), norm_nonneg z]

theorem three_points_longest (x y : Plane)
    (hx : ‖x‖ ≤ ‖x-y‖) (hy : ‖y‖ ≤ ‖x-y‖) (hxy : ‖x-y‖ ≤ 1) :
    ∃ w : Plane, ‖w‖ ≤ 1/Real.sqrt 3 ∧
      ‖w-x‖ ≤ 1/Real.sqrt 3 ∧ ‖w-y‖ ≤ 1/Real.sqrt 3 := by
  let a := ‖x‖^2
  let b := ‖y‖^2
  let j := inner ℝ x y
  let c := ‖x-y‖^2
  have habc : c = a+b-2*j := norm_sub_square _ _
  have hax : a ≤ c := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hby : b ≤ c := pow_le_pow_left₀ (norm_nonneg _) hy 2
  have hc : c ≤ 1 := by simpa [c] using (pow_le_pow_left₀ (norm_nonneg _) hxy 2)
  have ha : 0 ≤ a := sq_nonneg _
  have hb : 0 ≤ b := sq_nonneg _
  have hsym : inner ℝ y x = inner ℝ x y := real_inner_comm _ _
  by_cases h : j ≤ 0
  · let w := (1/2 : ℝ) • (x + y)
    have hw : ‖w‖^2 = (a+b+2*j)/4 := by
      change ‖(1/2 : ℝ) • (x+y)‖^2 = _
      rw [norm_smul, show ‖(1/2 : ℝ)‖ = 1/2 by norm_num, mul_pow,
        ← real_inner_self_eq_norm_sq (x+y), inner_add_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hsym]
      dsimp only [a,b,j]; ring
    have hA : w-x = (-1/2 : ℝ) • (x-y) := by dsimp only [w]; module
    have hB : w-y = (1/2 : ℝ) • (x-y) := by dsimp only [w]; module
    refine ⟨w, jung_norm_bound (by linarith), jung_norm_bound ?_, jung_norm_bound ?_⟩
    · rw [hA,norm_smul,show ‖(-1/2 : ℝ)‖ = 1/2 by norm_num, mul_pow]
      change 3*((1/2)^2*c) ≤ 1
      linarith
    · rw [hB,norm_smul,show ‖(1/2 : ℝ)‖ = 1/2 by norm_num, mul_pow]
      change 3*((1/2)^2*c) ≤ 1
      linarith
  · have hj : 0 < j := lt_of_not_ge h
    have hja : 2*j ≤ a := by linarith
    have hjb : 2*j ≤ b := by linarith
    have hprod : 4*j^2 ≤ a*b := by
      nlinarith [mul_le_mul hja hjb (by linarith : 0 ≤ 2*j) ha]
    let D := a*b-j^2
    have hD : 0 < D := by dsimp [D]; nlinarith [sq_pos_of_pos hj]
    let s := b*(a-j)/(2*D)
    let t := a*(b-j)/(2*D)
    let w := s • x + t • y
    have hwx : inner ℝ w x = a / 2 := by
      simp only [w, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      rw [hsym]
      change s*a+t*j=a/2
      dsimp only [s,t]; field_simp [hD.ne']; dsimp [D]; ring
    have hwy : inner ℝ w y = b / 2 := by
      simp only [w, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      change s*j+t*b=b/2
      dsimp only [s,t]; field_simp [hD.ne']; dsimp [D]; ring
    have hw : ‖w‖^2 = a*b*c/(4*D) := by
      rw [← real_inner_self_eq_norm_sq]
      calc
        inner ℝ w w = s * inner ℝ w x + t * inner ℝ w y := by
          change inner ℝ w (s • x + t • y) = _
          rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
        _ = a*b*c/(4*D) := by
          rw [hwx,hwy,habc]; dsimp only [s,t]; field_simp [hD.ne']; ring
    have hw' : 3 * ‖w‖^2 ≤ 1 := by
      rw [hw, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      have hh := mul_le_mul_of_nonneg_left hc (mul_nonneg ha hb)
      dsimp only [D]; linarith
    have h1 : ‖w-x‖^2 = ‖w‖^2 := by rw [norm_sub_square,hwx]; change _ + a - 2*(a/2) = _; ring
    have h2 : ‖w-y‖^2 = ‖w‖^2 := by rw [norm_sub_square,hwy]; change _ + b - 2*(b/2) = _; ring
    exact ⟨w, jung_norm_bound hw', jung_norm_bound (by simpa only [h1] using hw'),
      jung_norm_bound (by simpa only [h2] using hw')⟩

theorem ordered_triangle (o a b : Plane)
    (ha : dist a o ≤ dist a b) (hb : dist b o ≤ dist a b) (hab : dist a b ≤ 1) :
    ∃ w : Plane, dist w o ≤ 1/Real.sqrt 3 ∧ dist w a ≤ 1/Real.sqrt 3 ∧
      dist w b ≤ 1/Real.sqrt 3 := by
  have he : a-o-(b-o)=a-b := by abel
  rw [dist_eq_norm] at ha hb hab
  obtain ⟨w,hwo,hwa,hwb⟩ := three_points_longest (a-o) (b-o)
    (by simpa only [he,dist_eq_norm] using ha) (by simpa only [he,dist_eq_norm] using hb)
    (by rwa [he])
  use w+o
  simpa only [dist_eq_norm, add_sub_cancel_right, show w+o-a=w-(a-o) by abel,
    show w+o-b=w-(b-o) by abel] using And.intro hwo (And.intro hwa hwb)

theorem jung_three_points (a b c : Plane) (hab : dist a b ≤ 1)
    (hbc : dist b c ≤ 1) (hca : dist c a ≤ 1) :
    ∃ w : Plane, dist w a ≤ 1/Real.sqrt 3 ∧ dist w b ≤ 1/Real.sqrt 3 ∧
      dist w c ≤ 1/Real.sqrt 3 := by
  by_cases ha : dist a b ≤ dist b c
  · by_cases hc : dist c a ≤ dist b c
    · exact ordered_triangle a b c (by rwa [dist_comm b a]) hc hbc
    · obtain ⟨w,hw1,hw2,hw3⟩ := ordered_triangle b c a
        (by rw [dist_comm c b]; linarith) (by linarith) hca
      exact ⟨w,hw3,hw1,hw2⟩
  · by_cases hc : dist c a ≤ dist a b
    · obtain ⟨w,hw1,hw2,hw3⟩ := ordered_triangle c a b
        (by rwa [dist_comm a c]) (by linarith) hab
      exact ⟨w,hw2,hw3,hw1⟩
    · obtain ⟨w,hw1,hw2,hw3⟩ := ordered_triangle b c a
        (by rw [dist_comm c b]; linarith) (by linarith) hca
      exact ⟨w,hw3,hw1,hw2⟩

lemma planar_ball_of_triples (K : Set Plane) (hK : K.Nonempty) (R : ℝ)
    (h : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K,
      ∃ w : Plane, dist w a ≤ R ∧ dist w b ≤ R ∧ dist w c ≤ R) :
    ∃ w : Plane, ∀ a ∈ K, dist w a ≤ R := by
  classical
  obtain ⟨q, hq⟩ := hK
  let F (a : K) := Metric.closedBall (a : Plane) R
  have hinter : (⋂ a : K, F a).Nonempty := by
    apply Convex.helly_theorem_compact' (𝕜 := ℝ)
      (fun a : K => convex_closedBall (a : Plane) R)
      (fun a : K => isCompact_closedBall (a : Plane) R)
    intro I hI
    have hcard : I.card ≤ 3 := by simpa [Plane] using hI
    have hcover : ∃ a b c : K, ∀ i ∈ I, i = a ∨ i = b ∨ i = c := by
      have hc : I.card = 0 ∨ I.card = 1 ∨ I.card = 2 ∨ I.card = 3 := by omega
      rcases hc with h0 | h1 | h2 | h3
      · obtain rfl := Finset.card_eq_zero.mp h0
        exact ⟨⟨q, hq⟩, ⟨q, hq⟩, ⟨q, hq⟩, by simp⟩
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        exact ⟨a, a, a, by simp⟩
      · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp h2
        exact ⟨a, b, b, by simp⟩
      · obtain ⟨a, b, c, _, _, _, rfl⟩ := Finset.card_eq_three.mp h3
        exact ⟨a, b, c, by simp⟩
    obtain ⟨a, b, c, hcover⟩ := hcover
    obtain ⟨w, ha, hb, hc⟩ := h a a.property b b.property c c.property
    refine ⟨w, Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => ?_⟩
    rcases hcover i hi with rfl | rfl | rfl
    exacts [ha, hb, hc]
  obtain ⟨w, hw⟩ := hinter
  exact ⟨w, fun a ha => Set.mem_iInter.mp hw ⟨a, ha⟩⟩

theorem sharp_inradius_bounds {K : Set Plane} (hK : IsUnitWidthBody K) :
    1 - 1 / Real.sqrt 3 ≤ inradius K ∧ inradius K ≤ 1 / 2 := by
  obtain ⟨w,hw⟩ := planar_ball_of_triples K (hK.2.2.1.mono interior_subset) (1/Real.sqrt 3)
    (fun a ha b hb c hc => jung_three_points a b c (dist_le_one hK ha hb)
      (dist_le_one hK hb hc) (dist_le_one hK hc ha))
  refine ⟨le_csSup ?_ ?_, inradius_le_half hK⟩
  · exact ⟨1/2, fun r ⟨hr,c,hc⟩ => admissible_radius_le_half hK hr hc⟩
  · have hs : 1 ≤ Real.sqrt 3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
    exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).2 hs), w, ball_complement hK hw⟩

lemma triangle_variance (x a b c : Plane) :
    dist x a ^ 2 + dist x b ^ 2 + dist x c ^ 2 =
      3 * dist x ((1 / 3 : ℝ) • (a + b + c)) ^ 2 +
      (dist a b ^ 2 + dist a c ^ 2 + dist b c ^ 2) / 3 := by
  simp only [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_add_right, real_inner_smul_right, real_inner_comm]
  ring

lemma radius_add_dist_le_of_subset {x z : Plane} {r R : ℝ} (hr : 0 ≤ r)
    (h : 0 < dist x z) (hs : Metric.closedBall x r ⊆ Metric.closedBall z R) :
    r + dist x z ≤ R := by
  let t := r / dist x z
  have ht : 0 ≤ t := div_nonneg hr h.le
  have ht' : t * ‖x - z‖ = r := by
    rw [← dist_eq_norm]
    exact div_mul_cancel₀ _ h.ne'
  let y := x + t • (x - z)
  have hy : y ∈ Metric.closedBall x r := by
    change dist (x + t • (x - z)) x ≤ r
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul_of_nonneg ht, ht']
  have hyz : y - z = (1 + t) • (x - z) := by
    dsimp [y]
    rw [add_smul, one_smul]
    abel
  have hdist : dist y z = r + dist x z := by
    rw [dist_eq_norm, hyz, norm_smul_of_nonneg (by linarith : 0 ≤ 1 + t), add_mul, one_mul,
      ht', add_comm, ← dist_eq_norm]
  rw [← hdist]
  exact hs hy

lemma equilateral_inradius (v : Fin 3 → Plane)
    (hv : ∀ i j, i ≠ j → dist (v i) (v j) = 1) :
    inradius (reuleaux v) = 1 - 1 / Real.sqrt 3 := by
  let d := 1 / Real.sqrt 3
  have hd : 0 < d := by dsimp [d]; positivity
  have hd2 : d ^ 2 = 1 / 3 := by
    dsimp [d]
    norm_num [div_pow, Real.sq_sqrt]
  have h01 := hv 0 1 (by decide)
  have h02 := hv 0 2 (by decide)
  have h12 := hv 1 2 (by decide)
  let g := (1 / 3 : ℝ) • (v 0 + v 1 + v 2)
  have hsum (x : Plane) : dist x (v 0) ^ 2 + dist x (v 1) ^ 2 + dist x (v 2) ^ 2 =
      3 * dist x g ^ 2 + 1 := by
    have h := triangle_variance x (v 0) (v 1) (v 2)
    rw [h01, h02, h12] at h
    norm_num [g] at h ⊢
    exact h
  have hg (i : Fin 3) : dist g (v i) = d := by
    have h := hsum (v i)
    have hn : 0 ≤ dist (v i) g := dist_nonneg
    rw [dist_comm g (v i)]
    fin_cases i <;>
      simp_all only [Fin.isValue, Fin.reduceFinMk, dist_self,
        dist_comm (v 1) (v 0), dist_comm (v 2) (v 0), dist_comm (v 2) (v 1),
        one_pow] <;> nlinarith only [h, hd2, hd, hn]
  have hfar (x : Plane) : ∃ i, d ≤ dist x (v i) := by
    by_contra! small
    have hs (i : Fin 3) : dist x (v i) ^ 2 < d ^ 2 := by
      nlinarith only [mul_pos (sub_pos.mpr (small i))
        (add_pos_of_pos_of_nonneg hd (dist_nonneg (x := x) (y := v i)))]
    linarith [hs 0, hs 1, hs 2, hsum x, sq_nonneg (dist x g)]
  let radii := {r : ℝ | 0 ≤ r ∧ ∃ x : Plane, Metric.closedBall x r ⊆ reuleaux v}
  have hmem : 1 - d ∈ radii := by
    refine ⟨by nlinarith only [hd2, hd], g, ?_⟩
    intro x hx
    refine Set.mem_iInter.mpr fun i => ?_
    apply Metric.closedBall_subset_closedBall' (x := g) (y := v i) _ hx
    rw [hg i]
    linarith
  have hub : ∀ r ∈ radii, r ≤ 1 - d := by
    rintro r ⟨hr, x, hx⟩
    obtain ⟨i, hi⟩ := hfar x
    have hsub : Metric.closedBall x r ⊆ Metric.closedBall (v i) 1 := by
      intro y hy
      exact Set.mem_iInter.mp (hx hy) i
    linarith [radius_add_dist_le_of_subset hr (hd.trans_le hi) hsub]
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨_, hub⟩ hmem)

lemma reuleaux_compact (v : Fin 3 → Plane) : IsCompact (reuleaux v) :=
  (isCompact_closedBall (v 0) 1).of_isClosed_subset (isClosed_iInter fun _ => isClosed_closedBall)
    (Set.iInter_subset _ 0)

lemma interior_nonempty_of_inradius_pos {K : Set Plane} (hp : 0 < inradius K) :
    (interior K).Nonempty := by
  let radii := {r : ℝ | 0 ≤ r ∧ ∃ x : Plane, Metric.closedBall x r ⊆ K}
  change 0 < sSup radii at hp
  have hne : radii.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty] at hp
    exact lt_irrefl _ hp
  obtain ⟨t, ⟨_, c, hc⟩, ht⟩ := exists_lt_of_lt_csSup hne hp
  have hb : Metric.ball c t ⊆ K := Metric.ball_subset_closedBall.trans hc
  exact ⟨c, (Metric.isOpen_ball.subset_interior_iff.mpr hb) (Metric.mem_ball_self ht)⟩

open MeasureTheory Filter Topology

open scoped ContDiff

lemma continuousOn_integral_rpow {g : Plane → ℝ}
    (hg : Continuous g) (hc : HasCompactSupport g) :
    ContinuousOn (fun p : ℝ => ∫ x, g x ^ p) (Ioi 0) := by
  apply continuousOn_integral_of_compact_support (k := tsupport g) hc
  · exact (hg.comp continuous_snd).continuousOn.rpow continuous_fst.continuousOn
      (fun z hz => Or.inr hz.1)
  · intro p x hp hx
    rw [image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hp.ne']

theorem smoothRayleigh_den_pos {f : Plane → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hne : f ≠ 0)
    {q : ℝ} (hq : 0 < q) : 0 < ∫ x, |f x| ^ q := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  change f x ≠ 0 at hx
  have hc' : HasCompactSupport (fun x => |f x| ^ q) :=
    hc.comp_left (g := fun t : ℝ => |t| ^ q) (by simp [Real.zero_rpow hq.ne'])
  exact (hf.continuous.abs.rpow_const (fun _ => Or.inr hq.le)
      ).integral_pos_of_hasCompactSupport_nonneg_nonzero hc'
        (fun y => Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_pos_of_pos (abs_pos.mpr hx) q).ne'

theorem exists_smooth_trial {K : Set Plane} (hi : (interior K).Nonempty) :
    ∃ f : Plane → ℝ, f ≠ 0 ∧ ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ interior K := by
  obtain ⟨x, hx⟩ := hi
  obtain ⟨f, hsub, hc, hf, _, hfx⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (isOpen_interior.mem_nhds hx)
  refine ⟨f, ?_, hf, hc, hsub⟩
  intro h
  simp [h] at hfx

lemma trialValues_nonempty {K : Set Plane} (hi : (interior K).Nonempty) (p : ℝ) :
    {y : ℝ | ∃ f : Plane → ℝ, f ≠ 0 ∧ ContDiff ℝ ∞ f ∧ tsupport f ⊆ interior K ∧
      y = (∫ x, ‖fderiv ℝ f x‖ ^ p) / (∫ x, |f x| ^ p)}.Nonempty := by
  obtain ⟨f, hne, hf, _, hsub⟩ := exists_smooth_trial hi
  exact ⟨(∫ x, ‖fderiv ℝ f x‖ ^ p) / (∫ x, |f x| ^ p), f, hne, hf, hsub, rfl⟩

theorem firstEigenvalue_eventually_lt_add {K : Set Plane} (hK : IsCompact K)
    (hi : (interior K).Nonempty) {q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 q, firstEigenvalue K p < firstEigenvalue K q + ε := by
  let smoothRayleigh (f : Plane → ℝ) (p : ℝ) : ℝ :=
    (∫ x, ‖fderiv ℝ f x‖ ^ p) / (∫ x, |f x| ^ p)
  have continuousAt_smoothRayleigh {f : Plane → ℝ}
      (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hne : f ≠ 0)
      {q : ℝ} (hq : 0 < q) : ContinuousAt (smoothRayleigh f) q := by
    have hn := continuousOn_integral_rpow (hf.continuous_fderiv (by simp)).norm
      (hc.fderiv ℝ).norm
    have hd := continuousOn_integral_rpow hf.continuous.abs hc.abs
    exact (hn.continuousAt (isOpen_Ioi.mem_nhds hq)).div
      (hd.continuousAt (isOpen_Ioi.mem_nhds hq)) (smoothRayleigh_den_pos hf hc hne hq).ne'
  let trialValues (K : Set Plane) (p : ℝ) : Set ℝ :=
    {y | ∃ f : Plane → ℝ, f ≠ 0 ∧ ContDiff ℝ ∞ f ∧ tsupport f ⊆ interior K ∧
      y = smoothRayleigh f p}
  have trialValues_bddBelow (K : Set Plane) (p : ℝ) : BddBelow (trialValues K p) := by
    refine ⟨0, ?_⟩
    rintro y ⟨f, _, _, _, rfl⟩
    exact div_nonneg (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _)
      (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _)
  have firstEigenvalue_le_smoothRayleigh {K : Set Plane} {f : Plane → ℝ}
      (hne : f ≠ 0) (hf : ContDiff ℝ ∞ f) (hsub : tsupport f ⊆ interior K) (p : ℝ) :
      firstEigenvalue K p ≤ smoothRayleigh f p := by
    exact csInf_le (trialValues_bddBelow K p) ⟨f, hne, hf, hsub, rfl⟩
  obtain ⟨y, ⟨f, hne, hf, hsub, rfl⟩, hy⟩ :=
    Real.lt_sInf_add_pos (trialValues_nonempty hi q) hε
  have hc : HasCompactSupport f :=
    hK.of_isClosed_subset (isClosed_tsupport _) (hsub.trans interior_subset)
  have hevent := (continuousAt_smoothRayleigh hf hc hne hq).tendsto.eventually_lt_const hy
  filter_upwards [hevent] with p hp
  exact lt_of_le_of_lt (firstEigenvalue_le_smoothRayleigh hne hf hsub p) hp

lemma eigen_one_power_test {K : Set Plane} {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ interior K) (hn : f ≠ 0)
    {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) :
    firstEigenvalue K 1 * (∫ x, |f x| ^ p) ≤ p * ∫ x, |f x|^(p-1) * ‖fderiv ℝ f x‖ := by
  let regularizedPower (p ε t : ℝ) : ℝ :=
    (t ^ 2 + ε) ^ (p / 2) - ε ^ (p / 2)
  have regularizedPower_zero (p ε : ℝ) : regularizedPower p ε 0 = 0 := by
    simp [regularizedPower]
  have regularizedPower_nonneg {p ε : ℝ} (hp : 0 ≤ p) (hε : 0 < ε) (t : ℝ) :
      0 ≤ regularizedPower p ε t :=
    sub_nonneg.mpr (Real.rpow_le_rpow hε.le (by nlinarith [sq_nonneg t]) (by linarith))
  have regularizedPower_pos {p ε t : ℝ} (hp : 0 < p) (hε : 0 < ε) (ht : t ≠ 0) :
      0 < regularizedPower p ε t :=
    sub_pos.mpr (Real.rpow_lt_rpow hε.le (by nlinarith [sq_pos_of_ne_zero ht]) (by linarith))
  have regularizedPower_smooth {p ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (regularizedPower p ε) :=
    ((((contDiff_id.pow 2).add contDiff_const).rpow_const_of_ne
      (fun x : ℝ => by change x^2 + ε ≠ 0; positivity)).sub contDiff_const)
  have regularizedPower_derivative {p ε : ℝ} (hε : 0 < ε) (t : ℝ) :
      HasDerivAt (regularizedPower p ε) (p*t*(t^2+ε)^(p/2-1)) t := by
    have h0 : HasDerivAt (fun s : ℝ => s^2+ε) (2*t) t := by
      simpa using ((hasDerivAt_pow 2 t).add_const ε)
    have hd := (h0.rpow_const (p := p/2) (Or.inl (by positivity))).sub_const (ε^(p/2))
    rw [show p*t = 2*t*(p/2) by ring]
    exact hd
  have regularizedPower_sq_rpow (t q : ℝ) : (t^2) ^ q = |t| ^ (2*q) := by
    rw [Real.rpow_mul (abs_nonneg t), Real.rpow_two, sq_abs]
  have regularizedPower_derivative_bound {p ε : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (hε : 0 < ε)
      (t : ℝ) : |p*t*(t^2+ε)^(p/2-1)| ≤ p*|t|^(p-1) := by
    by_cases ht : t=0
    · subst t; simp [Real.zero_rpow (by linarith : p-1 ≠ 0)]
    have hr : 0 < t^2 := sq_pos_of_ne_zero ht
    have h := Real.rpow_le_rpow_of_nonpos hr (by linarith : t^2 ≤ t^2+ε) (by linarith : p/2-1 ≤ 0)
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < p), abs_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ t^2+ε) (p/2-1))]
    calc
      p * |t| * (t^2+ε)^(p/2-1) ≤ p * |t| * (t^2)^(p/2-1) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = p * |t|^(p-1) := by
        rw [regularizedPower_sq_rpow, mul_assoc, mul_comm |t|,
          ← Real.rpow_add_one (abs_ne_zero.mpr ht)]
        congr 2
        ring
  have regularizedPower_le {p ε : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (hε : 0 < ε) (t : ℝ) :
      regularizedPower p ε t ≤ |t|^p := by
    have h := Real.rpow_add_le_add_rpow (sq_nonneg t) hε.le (by linarith : 0 ≤ p/2) (by linarith)
    rw [regularizedPower_sq_rpow, show 2*(p/2)=p by ring] at h
    unfold regularizedPower
    linarith
  have regularized_fderiv_le {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
      {p ε : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (hε : 0 < ε) (x : Plane) :
      ‖fderiv ℝ (regularizedPower p ε ∘ f) x‖ ≤ p * |f x|^(p-1) * ‖fderiv ℝ f x‖ := by
    have hd := (regularizedPower_derivative hε (f x) (p := p)).comp_hasFDerivAt x
      ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt)
    rw [hd.fderiv, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (regularizedPower_derivative_bound hp hp2 hε _) (norm_nonneg _)
  have eigen_one_regularized {K : Set Plane} {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
      (hc : HasCompactSupport f) (hs : tsupport f ⊆ interior K) (hn : f ≠ 0)
      {p ε : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (hε : 0 < ε) :
      firstEigenvalue K 1 * (∫ x, regularizedPower p ε (f x)) ≤
        p * ∫ x, |f x|^(p-1) * ‖fderiv ℝ f x‖ := by
    let g := regularizedPower p ε ∘ f
    have hg : ContDiff ℝ ∞ g := (regularizedPower_smooth hε).comp hf
    have hcG : HasCompactSupport g := hc.comp_left (regularizedPower_zero _ _)
    have hsG : tsupport g ⊆ interior K := (tsupport_comp_subset (regularizedPower_zero _ _) f).trans hs
    have hG0 : ∀ x, 0 ≤ g x := fun x => regularizedPower_nonneg (by linarith) hε _
    obtain ⟨y,hy⟩ : ∃ y, f y ≠ 0 := by simpa only [Function.ne_iff, Pi.zero_apply] using hn
    have hyG : g y ≠ 0 := (regularizedPower_pos (by linarith : 0 < p) hε hy).ne'
    have hG : g ≠ 0 := fun he => hyG (congrFun he y)
    have hden : 0 < ∫ x, g x := hg.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      hcG hG0 hyG
    have hq : firstEigenvalue K 1 ≤ (∫ x, ‖fderiv ℝ g x‖) / ∫ x, g x := by
      apply csInf_le
      · refine ⟨0, ?_⟩
        rintro q ⟨v,_,_,_,rfl⟩
        exact div_nonneg (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _)
          (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _)
      · refine ⟨g,hG,hg,hsG,?_⟩
        simp only [Real.rpow_eq_pow, Real.rpow_one, abs_of_nonneg (hG0 _)]
    have hW : Continuous (fun x => |f x|^(p-1) * ‖fderiv ℝ f x‖) :=
      (hf.continuous.abs.rpow_const fun _ => Or.inr (by linarith)).mul (hf.continuous_fderiv (by simp)).norm
    have hWt : HasCompactSupport (fun x => |f x|^(p-1) * ‖fderiv ℝ f x‖) :=
      (HasCompactSupport.comp_left (g := fun s : ℝ => |s|^(p-1)) hc
        (by simp [Real.zero_rpow (by linarith : p-1 ≠ 0)])).mul_right
    calc
      firstEigenvalue K 1 * (∫ x, regularizedPower p ε (f x)) ≤ ∫ x, ‖fderiv ℝ g x‖ :=
        (le_div_iff₀ hden).mp hq
      _ ≤ ∫ x, p * (|f x|^(p-1) * ‖fderiv ℝ f x‖) := by
        apply integral_mono
        · exact (hg.continuous_fderiv (by simp)).norm.integrable_of_hasCompactSupport
            ((hcG.fderiv ℝ).comp_left norm_zero)
        · exact (hW.integrable_of_hasCompactSupport hWt).const_mul _
        · intro x
          simpa only [mul_assoc] using regularized_fderiv_le hf hp hp2 hε x
      _ = _ := integral_const_mul _ _
  let e (n : ℕ) := (1/2 : ℝ)^n
  have he : ∀ n, 0 < e n := fun n => by dsimp [e]; positivity
  have ht : Tendsto e atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hp0 : 0 < p/2 := by linarith
  have hall : Tendsto (fun n => ∫ x, regularizedPower p (e n) (f x)) atTop
      (𝓝 (∫ x, |f x|^p)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => |f x|^p)
    · exact fun n => ((regularizedPower_smooth (he n)).comp hf).continuous.aestronglyMeasurable
    · exact (hf.continuous.abs.rpow_const (fun _ => Or.inr (by linarith))).integrable_of_hasCompactSupport
        (hc.comp_left (g := fun t : ℝ => |t|^p) (by simp [Real.zero_rpow (by linarith : p ≠ 0)]))
    · intro n
      apply Eventually.of_forall
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (regularizedPower_nonneg (by linarith) (he n) _)]
      exact regularizedPower_le hp hp2 (he n) _
    · apply Eventually.of_forall
      intro x
      have h1 := ((ht.const_add ((f x)^2)).rpow_const (Or.inr hp0.le)).sub
        (ht.rpow_const (Or.inr hp0.le))
      simpa only [add_zero, Real.zero_rpow hp0.ne', sub_zero, regularizedPower_sq_rpow,
        show 2*(p/2)=p by ring, regularizedPower] using h1
  exact le_of_tendsto_of_tendsto (hall.const_mul (firstEigenvalue K 1)) tendsto_const_nhds
    (Eventually.of_forall fun n => eigen_one_regularized hf hc hs hn hp hp2 (he n))

theorem holder_for_test {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) {p : ℝ} (hp : 1 < p) :
    (∫ x, |f x| ^ (p-1) * ‖fderiv ℝ f x‖) ≤
      (∫ x, |f x| ^ p) ^ (1 - 1/p) * (∫ x, ‖fderiv ℝ f x‖ ^ p) ^ (1/p) := by
  have hq := (Real.HolderConjugate.conjExponent hp).symm
  have hp0 : 0 < p := by linarith
  have hpos : 0 < p - 1 := by linarith
  have hcont : Continuous (fun x => |f x| ^ (p-1)) :=
    hf.continuous.abs.rpow_const (fun _ => Or.inr hpos.le)
  have hc' : HasCompactSupport (fun x => |f x| ^ (p-1)) :=
    hc.abs.rpow_const hpos.ne'
  have ha : MemLp (fun x => |f x| ^ (p-1)) (ENNReal.ofReal (Real.conjExponent p)) volume :=
    hcont.memLp_of_hasCompactSupport hc'
  have hb : MemLp (fun x => ‖fderiv ℝ f x‖) (ENNReal.ofReal p) volume :=
    (hf.continuous_fderiv (by simp)).norm.memLp_of_hasCompactSupport (hc.fderiv (𝕜 := ℝ)).norm
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hq
    (Filter.Eventually.of_forall (fun x => Real.rpow_nonneg (abs_nonneg (f x)) _))
    (Filter.Eventually.of_forall (fun x => norm_nonneg (fderiv ℝ f x))) ha hb
  have hprod : (p - 1) * Real.conjExponent p = p := by
    rw [Real.conjExponent]; field_simp
  have hinv : 1 / Real.conjExponent p = 1 - 1 / p := by
    rw [Real.conjExponent]; field_simp
  simpa only [← Real.rpow_mul (abs_nonneg _), hprod, hinv] using h

theorem quotient_lower_of_power_test {M N C p : ℝ} (hM : 0 < M) (hN : 0 ≤ N)
    (hC : 0 ≤ C) (hp : 0 < p)
    (h : C*M ≤ p * (M ^ (1 - 1/p) * N ^ (1/p))) :
    (C/p)^p ≤ N/M := by
  have hh : C / p ≤ (N/M) ^ p⁻¹ := by
    rw [Real.div_rpow hN hM.le, le_div_iff₀ (Real.rpow_pos_of_pos hM _),
      div_mul_eq_mul_div, div_le_iff₀ hp]
    have hpow : M ^ (1-1/p) * M ^ p⁻¹ = M := by
      rw [← Real.rpow_add hM, one_div, sub_add_cancel, Real.rpow_one]
    have he := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hM.le p⁻¹)
    have hfact : (C * M ^ p⁻¹) * M ≤ (N ^ p⁻¹ * p) * M := by
      calc
        _ = C*M * M ^ p⁻¹ := by ring
        _ ≤ _ := he
        _ = (N ^ p⁻¹ * p) * (M ^ (1-1/p) * M ^ p⁻¹) := by rw [one_div p]; ring
        _ = _ := by rw [hpow]
    exact (le_of_mul_le_mul_right hfact hM)
  exact (Real.le_rpow_inv_iff_of_pos (div_nonneg hC hp.le) (div_nonneg hN hM.le) hp).mp hh

theorem power_lower_firstEigenvalue {K : Set Plane} (hk : IsCompact K)
    (hi : (interior K).Nonempty) {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) :
    (firstEigenvalue K 1 / p)^p ≤ firstEigenvalue K p := by
  have hnonneg : 0 ≤ firstEigenvalue K 1 := by
    apply le_csInf (trialValues_nonempty hi 1)
    rintro q ⟨f, _, _, _, rfl⟩
    exact div_nonneg (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _)
      (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _)
  apply le_csInf (trialValues_nonempty hi p)
  rintro q ⟨f, hne, hf, hsub, rfl⟩
  have hc : HasCompactSupport f := hk.of_isClosed_subset (isClosed_tsupport _) (hsub.trans interior_subset)
  have hpos : 0 < p := by linarith
  have hbound := eigen_one_power_test hf hc hsub hne hp hp2
  apply quotient_lower_of_power_test (smoothRayleigh_den_pos hf hc hne hpos)
    (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) p) hnonneg hpos
  exact hbound.trans (mul_le_mul_of_nonneg_left (holder_for_test hf hc hp) hpos.le)

theorem tendsto_firstEigenvalue_one {K : Set Plane} (hk : IsCompact K)
    (hi : (interior K).Nonempty) :
    Tendsto (firstEigenvalue K) (𝓝[>] (1 : ℝ)) (𝓝 (firstEigenvalue K 1)) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have hc : ContinuousAt (fun p : ℝ => (firstEigenvalue K 1 / p)^p) 1 :=
      (continuousAt_const.div continuousAt_id one_ne_zero).rpow continuousAt_id (Or.inr zero_lt_one)
    have hφ : a < (firstEigenvalue K 1 / (1:ℝ))^(1:ℝ) := by simpa using ha
    have hnear := hc.tendsto.eventually_const_lt hφ
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)).filter_mono nhdsWithin_le_nhds] with p h h1 h2
    exact h.trans_le (power_lower_firstEigenvalue hk hi h1 h2.le)
  · have he := firstEigenvalue_eventually_lt_add hk hi (q := 1) zero_lt_one (sub_pos.mpr hb)
    simp only [add_sub_cancel] at he
    exact he.filter_mono nhdsWithin_le_nhds

theorem firstEigenvalue_one_le_of_forall_gt_one {A B : Set Plane}
    (ha : IsCompact A) (hiA : (interior A).Nonempty)
    (hb : IsCompact B) (hiB : (interior B).Nonempty)
    (h : ∀ p : ℝ, 1 < p → firstEigenvalue A p ≤ firstEigenvalue B p) :
    firstEigenvalue A 1 ≤ firstEigenvalue B 1 := by
  apply le_of_tendsto_of_tendsto (tendsto_firstEigenvalue_one ha hiA) (tendsto_firstEigenvalue_one hb hiB)
  filter_upwards [self_mem_nhdsWithin] with p hp using h p hp

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2011_07244.main := by
  intro h1 h2 v hv K hK
  obtain ⟨hlo, hhi⟩ := sharp_inradius_bounds hK
  have hs : 1 < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hpos : 0 < 1 - 1 / Real.sqrt 3 :=
    sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < Real.sqrt 3)).2 (by linarith))
  have spectral (p : ℝ) (hp : 1 < p) : firstEigenvalue K p ≤ firstEigenvalue (reuleaux v) p := by
    obtain ⟨u, hu, hside, hcap⟩ := h1 K hK p hp
    exact hcap.trans (h2 (inradius K) hlo hhi u hu hside v hv p hp)
  constructor
  · intro p hp
    rcases hp.eq_or_lt with rfl | hp
    · apply firstEigenvalue_one_le_of_forall_gt_one hK.1 hK.2.2.1 (reuleaux_compact v) _ spectral
      exact interior_nonempty_of_inradius_pos ((equilateral_inradius v hv).symm ▸ hpos)
    · exact spectral p hp
  · rw [equilateral_inradius v hv]
    exact inv_anti₀ hpos hlo

end OMA.R_arxiv_2011_07244_R1

end

section

open Set Metric MeasureTheory

open scoped ContDiff

open OMA.S_arxiv_2011_07244

open OMA.R_arxiv_2011_07244_R1

namespace BlaschkeLebesgue.Caps

def trialValues (K : Set Plane) (p : ℝ) : Set ℝ :=
  {q | ∃ f : Plane → ℝ, f ≠ 0 ∧ ContDiff ℝ ∞ f ∧ tsupport f ⊆ interior K ∧
    q = (∫ x, ‖fderiv ℝ f x‖ ^ p) / (∫ x, |f x| ^ p)}

theorem eigenvalue_antitone {S K : Set Plane} (hSK : S ⊆ K)
    (hS : (interior S).Nonempty) (p : ℝ) : firstEigenvalue K p ≤ firstEigenvalue S p := by
  apply le_csInf (trialValues_nonempty hS p)
  rintro q ⟨f, hne, hf, hs, rfl⟩
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨g, _, _, _, rfl⟩
    exact div_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  · exact ⟨f, hne, hf, hs.trans (interior_mono hSK), rfl⟩

theorem rigid_measurePreserving (e : Plane ≃ᵃⁱ[ℝ] Plane) :
    MeasurePreserving e volume volume := by
  have he : (e : Plane → Plane) = (fun x => x + e 0) ∘ e.linearIsometryEquiv := by
    funext x
    simpa using e.map_vadd (0 : Plane) x
  rw [he]
  exact (measurePreserving_add_right volume (e 0)).comp e.linearIsometryEquiv.measurePreserving

theorem rigid_fderiv_norm (e : Plane ≃ᵃⁱ[ℝ] Plane) {f : Plane → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : Plane) :
    ‖fderiv ℝ (f ∘ e) x‖ = ‖fderiv ℝ f (e x)‖ := by
  have he : HasFDerivAt (e : Plane → Plane) (e.linearIsometryEquiv : Plane →L[ℝ] Plane) x :=
    e.toAffineIsometry.toContinuousAffineMap.hasFDerivAt
  rw [((hf.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x he).fderiv]
  exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ _

theorem rigid_trial_pullback {K : Set Plane} (e : Plane ≃ᵃⁱ[ℝ] Plane) (p : ℝ) :
    trialValues K p ⊆ trialValues (e ⁻¹' K) p := by
  rintro q ⟨f, hn, hf, hs, rfl⟩
  refine ⟨f ∘ e, ?_, hf.comp e.toAffineIsometry.toContinuousAffineMap.contDiff, ?_, ?_⟩
  · intro hz
    apply hn
    funext y
    obtain ⟨x,rfl⟩ := e.surjective y
    exact congrFun hz x
  · change tsupport (f ∘ e.toHomeomorph) ⊆ interior (e.toHomeomorph ⁻¹' K)
    rw [tsupport_comp_eq_preimage, ← e.toHomeomorph.preimage_interior]
    exact preimage_mono hs
  · simp_rw [rigid_fderiv_norm e hf]
    have h (g : Plane → ℝ) : (∫ x, g (e x)) = ∫ x, g x :=
      (rigid_measurePreserving e).integral_comp e.toHomeomorph.measurableEmbedding g
    rw [h (fun x => ‖fderiv ℝ f x‖ ^ p), show (∫ x, |(f ∘ e) x| ^ p) =
      (∫ x, |f x| ^ p) from h (fun x => |f x| ^ p)]

theorem eigenvalue_preimage_rigid (K : Set Plane) (e : Plane ≃ᵃⁱ[ℝ] Plane) (p : ℝ) :
    firstEigenvalue (e ⁻¹' K) p = firstEigenvalue K p := by
  change sInf (trialValues (e ⁻¹' K) p) = sInf (trialValues K p)
  apply congrArg sInf
  apply Subset.antisymm _ (rigid_trial_pullback e p)
  intro q hq
  have ht := rigid_trial_pullback e.symm p hq
  simpa [← preimage_comp, Function.comp_def] using ht

def capBody (c : Plane) (r : ℝ) (a : Fin 3 → Plane) : Set Plane :=
  ⋃ i : Fin 3, {x | ∀ z : Plane, closedBall c r ⊆ closedBall z 1 →
    a i ∈ closedBall z 1 → x ∈ closedBall z 1}

theorem disk_subset_capBody (c : Plane) (r : ℝ) (a : Fin 3 → Plane) :
    closedBall c r ⊆ capBody c r a := by
  intro x hx
  exact mem_iUnion.mpr ⟨0, fun _ h _ => h hx⟩

theorem capBody_subset {K : Set Plane} (hK : IsUnitWidthBody K) {c : Plane} {r : ℝ}
    {a : Fin 3 → Plane} (hc : closedBall c r ⊆ K) (ha : ∀ i, a i ∈ K) :
    capBody c r a ⊆ K := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  apply mem_of_dist_le_one hK
  intro y hy
  have hcover : K ⊆ closedBall y 1 := fun _ hz => dist_le_one hK hz hy
  exact hi y (hc.trans hcover) (hcover (ha i))

theorem eigenvalue_le_inscribed_caps {K : Set Plane} (hK : IsUnitWidthBody K)
    {c : Plane} {r : ℝ} (hr : 0 < r) {a : Fin 3 → Plane}
    (hc : closedBall c r ⊆ K) (ha : ∀ i, a i ∈ K) (p : ℝ) :
    firstEigenvalue K p ≤ firstEigenvalue (capBody c r a) p := by
  apply eigenvalue_antitone (capBody_subset hK hc ha)
  have hball : ball c r ⊆ capBody c r a := ball_subset_closedBall.trans (disk_subset_capBody c r a)
  exact ⟨c, (interior_maximal hball isOpen_ball) (mem_ball_self hr)⟩

end BlaschkeLebesgue.Caps

end

section

open Set Metric MeasureTheory Filter Function

open scoped Topology ContDiff NNReal

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.Caps

namespace BlaschkeLebesgue.SectorTransplant

variable {ι : Type*} [Fintype ι]

theorem glue_lipschitz (S : ι → Set Plane) (closed : ∀ i, IsClosed (S i))
    (cover : ⋃ i, S i = univ) (f : ι → Plane → ℝ) {L : ℝ≥0}
    (lip : ∀ i, LipschitzWith L (f i))
    (agree : ∀ i j x, x ∈ S i → x ∈ S j → f i x = f j x) :
    ∃ w : Plane → ℝ, LipschitzWith L w ∧ ∀ i, EqOn w (f i) (S i) := by
  classical
  have pick (x : Plane) : ∃ i, x ∈ S i := mem_iUnion.mp (cover ▸ mem_univ x)
  let w (x : Plane) := f (pick x).choose x
  have hw (i : ι) : EqOn w (f i) (S i) :=
    fun x hx => agree _ i x (pick x).choose_spec hx
  have wc : Continuous w := (locallyFinite_of_finite S).continuous cover closed fun i =>
    (lip i).continuous.continuousOn.congr (hw i)
  have near (x : Plane) : ∀ᶠ y in 𝓝 x, dist (w y) (w x) ≤ L * dist y x := by
    have avoid (i : ι) : ∀ᶠ y in 𝓝 x, y ∈ S i → x ∈ S i := by
      by_cases hx : x ∈ S i
      · exact Eventually.of_forall fun _ _ => hx
      · filter_upwards [(closed i).isOpen_compl.mem_nhds hx] with y hy
        exact fun hi => False.elim (hy hi)
    filter_upwards [eventually_all.mpr avoid] with y hy
    obtain ⟨i, hi⟩ := pick y
    rw [hw i hi, hw i (hy i hi)]
    exact (lip i).dist_le_mul y x
  refine ⟨w, LipschitzWith.of_dist_le_mul fun x y => ?_, hw⟩
  let path (t : ℝ) := y + t • (x-y)
  have path_cont : Continuous path := by dsimp [path]; fun_prop
  let good := {t : ℝ | dist (w (path t)) (w y) ≤ L * (t * ‖x-y‖)}
  have hclosed : IsClosed good := isClosed_le ((wc.comp path_cont).dist continuous_const)
    (continuous_const.mul (continuous_id.mul continuous_const))
  have zero : (0:ℝ) ∈ good := by simp [good, path]
  have next (t : ℝ) (ht : t ∈ good ∩ Ico 0 1) : good ∈ 𝓝[>] t := by
    have hn := (path_cont.continuousAt.tendsto.eventually (near (path t))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi t))
    filter_upwards [hn, self_mem_nhdsWithin] with z hz hzt
    have heq : path z - path t = (z-t) • (x-y) := by dsimp [path]; module
    have hpath : dist (path z) (path t) = (z-t)*‖x-y‖ := by
      rw [dist_eq_norm, heq, norm_smul_of_nonneg (sub_nonneg.mpr (le_of_lt hzt))]
    change dist (w (path z)) (w y) ≤ _
    have ht' := ht.1
    change dist (w (path t)) (w y) ≤ _ at ht'
    rw [hpath] at hz
    nlinarith only [hz, ht', dist_triangle (w (path z)) (w (path t)) (w y)]
  have h1 := (hclosed.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin zero next
    (right_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 1))
  simpa [good, path, dist_eq_norm] using h1

theorem integral_of_rigid_pieces (S : ι → Set Plane) (e : ι → Plane ≃ᵃⁱ[ℝ] Plane)
    (hS : ∀ i, IsOpen (S i)) (hd : Pairwise (Disjoint on S))
    (he : Pairwise (Disjoint on fun i => e i '' S i))
    (hc : ∀ᵐ x : Plane, x ∈ ⋃ i, S i) (hc' : ∀ᵐ x : Plane, x ∈ ⋃ i, e i '' S i)
    {g f : Plane → ℝ} (hf : Integrable f)
    (hag : ∀ i, EqOn g (f ∘ e i) (S i)) : (∫ x, g x) = ∫ x, f x := by
  have hpiece (i : ι) : IntegrableOn g (S i) := by
    have h := ((rigid_measurePreserving (e i)).integrableOn_image
      (e i).toHomeomorph.measurableEmbedding).mp (hf.integrableOn (s := e i '' S i))
    exact h.congr_fun (hag i).symm (hS i).measurableSet
  calc
    _ = ∫ x in ⋃ i, S i, g x := integral_eq_setIntegral hc _
    _ = ∑ i, ∫ x in S i, g x := integral_iUnion_fintype (fun i => (hS i).measurableSet) hd hpiece
    _ = ∑ i, ∫ x in e i '' S i, f x := by
      apply Finset.sum_congr rfl
      intro i _
      rw [(rigid_measurePreserving (e i)).setIntegral_image_emb (e i).toHomeomorph.measurableEmbedding]
      exact setIntegral_congr_fun (hS i).measurableSet (hag i)
    _ = ∫ x in ⋃ i, e i '' S i, f x := (integral_iUnion_fintype
      (fun i => ((e i).toHomeomorph.isOpenMap _ (hS i)).measurableSet) he fun _ => hf.integrableOn).symm
    _ = _ := (integral_eq_setIntegral hc' _).symm

structure Dissection (ι : Type*) where
  piece : ι → Set Plane
  move : ι → Plane ≃ᵃⁱ[ℝ] Plane
  isOpen : ∀ i, IsOpen (piece i)
  disjoint : Pairwise (Disjoint on piece)
  imagesDisjoint : Pairwise (Disjoint on fun i => move i '' piece i)
  closuresCover : ⋃ i, closure (piece i) = univ
  coverAE : ∀ᵐ x : Plane, x ∈ ⋃ i, piece i
  imagesCoverAE : ∀ᵐ x : Plane, x ∈ ⋃ i, move i '' piece i

theorem transplant (D : Dissection ι) {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) {p : ℝ} (hp : 0 < p)
    (agree : ∀ i j x, x ∈ closure (D.piece i) → x ∈ closure (D.piece j) →
      f (D.move i x) = f (D.move j x)) :
    ∃ w : Plane → ℝ, (∃ L, LipschitzWith L w) ∧
      tsupport w ⊆ ⋃ i, closure (D.piece i) ∩ (D.move i) ⁻¹' tsupport f ∧
      (∀ i, EqOn w (f ∘ D.move i) (closure (D.piece i))) ∧
      (∫ x, |w x| ^ p) = (∫ x, |f x| ^ p) ∧
      (∫ x, ‖fderiv ℝ w x‖ ^ p) = (∫ x, ‖fderiv ℝ f x‖ ^ p) := by
  obtain ⟨L, hlip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hf (by simp)
  have lips (i : ι) : LipschitzWith L (f ∘ D.move i) := by
    simpa using hlip.comp (D.move i).isometry.lipschitz
  obtain ⟨w, hw, hwg⟩ := glue_lipschitz _ (fun _ => isClosed_closure) D.closuresCover
    (fun i => f ∘ D.move i) lips agree
  refine ⟨w, ⟨L, hw⟩, ?_, hwg, ?_, ?_⟩
  · apply closure_minimal _ (isClosed_iUnion_of_finite fun i =>
      isClosed_closure.inter ((isClosed_tsupport f).preimage (D.move i).continuous))
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (D.closuresCover ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨i, hi, subset_closure (by
      change f (D.move i x) ≠ 0
      simpa only [hwg i hi, comp_apply] using (show w x ≠ 0 from hx))⟩
  · apply integral_of_rigid_pieces _ _ D.isOpen D.disjoint D.imagesDisjoint D.coverAE D.imagesCoverAE
    · exact (hf.continuous.abs.rpow_const fun _ => Or.inr hp.le).integrable_of_hasCompactSupport
        (hc.abs.rpow_const hp.ne')
    · intro i x hx
      change |w x| ^ p = |f (D.move i x)| ^ p
      rw [hwg i (subset_closure hx), comp_apply]
  · apply integral_of_rigid_pieces _ _ D.isOpen D.disjoint D.imagesDisjoint D.coverAE D.imagesCoverAE
    · exact ((hf.continuous_fderiv (by simp)).norm.rpow_const fun _ => Or.inr hp.le
        ).integrable_of_hasCompactSupport ((hc.fderiv ℝ).norm.rpow_const hp.ne')
    · intro i x hx
      have heq : w =ᶠ[𝓝 x] f ∘ D.move i :=
        Filter.mem_of_superset ((D.isOpen i).mem_nhds hx) fun y hy => hwg i (subset_closure hy)
      change ‖fderiv ℝ w x‖ ^ p = ‖fderiv ℝ f (D.move i x)‖ ^ p
      rw [heq.fderiv_eq, rigid_fderiv_norm (D.move i) hf x]

end BlaschkeLebesgue.SectorTransplant

end

section

open Set Metric MeasureTheory Filter Function

open scoped Topology RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.SectorTransplant

namespace BlaschkeLebesgue.PlanarArcs

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

local instance : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩

noncomputable def chart : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

noncomputable def ray (t : ℝ) : Plane := chart.symm (Circle.exp t)

noncomputable def phase (x : Plane) : Real.Angle := (chart x).arg

noncomputable def turn (t : ℝ) : Plane ≃ₗᵢ[ℝ] Plane :=
  (chart.trans (_root_.rotation (Circle.exp t))).trans chart.symm

noncomputable def mirror : Plane ≃ₗᵢ[ℝ] Plane :=
  (chart.trans Complex.conjLIE).trans chart.symm

theorem norm_ray (t : ℝ) : ‖ray t‖ = 1 := by
  simp [ray]

theorem turn_ray (s t : ℝ) : turn s (ray t) = ray (s+t) := by
  simp [turn, ray, _root_.rotation_apply, Circle.exp_add]

theorem mirror_ray (t : ℝ) : mirror (ray t) = ray (-t) := by
  change chart.symm (Complex.conjLIE (chart (chart.symm _))) = chart.symm _
  rw [LinearIsometryEquiv.apply_symm_apply, Circle.exp_neg, Circle.coe_inv_eq_conj]
  rfl

theorem phase_ray (t : ℝ) : phase (ray t) = (t : Real.Angle) := by
  simpa only [phase, ray, LinearIsometryEquiv.apply_symm_apply, Real.Angle.toCircle_coe]
    using Real.Angle.arg_toCircle (t : Real.Angle)

theorem phase_turn (s : ℝ) {x : Plane} (hx : x ≠ 0) :
    phase (turn s x) = (s : Real.Angle) + phase x := by
  have hc : chart x ≠ 0 := by simpa using hx
  change ((chart (chart.symm (_root_.rotation (Circle.exp s) (chart x)))).arg : Real.Angle) = _
  rw [LinearIsometryEquiv.apply_symm_apply, _root_.rotation_apply,
    Complex.arg_mul_coe_angle (Circle.exp s).coe_ne_zero hc]
  simp only [← Real.Angle.toCircle_coe, Real.Angle.arg_toCircle, phase]

theorem eq_norm_smul_ray {x : Plane} {t : ℝ} (h : phase x = (t : Real.Angle)) :
    x = ‖x‖ • ray t := by
  apply chart.injective
  rw [map_smul, ray, LinearIsometryEquiv.apply_symm_apply]
  have harg := congrArg Real.Angle.toCircle h
  change Circle.exp (chart x).arg = Circle.exp t at harg
  rw [← harg, ← chart.norm_map x]
  exact (Complex.norm_mul_exp_arg_mul_I _).symm

def sector (a b : ℝ) : Set Plane :=
  {x | x ≠ 0 ∧ phase x ∈ ((↑) : ℝ → Real.Angle) '' Ioo a b}

theorem isOpen_sector (a b : ℝ) : IsOpen (sector a b) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx, ht⟩
  have ho : IsOpen (((↑) : ℝ → Real.Angle) '' Ioo a b) :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hc : ContinuousAt phase x :=
    (Complex.continuousAt_arg_coe_angle (by simpa using hx)).comp chart.continuous.continuousAt
  exact inter_mem (isOpen_ne.mem_nhds hx) (hc (ho.mem_nhds ht))

theorem mem_closed_sector_of_mem_closure {a b : ℝ} {x : Plane} (hx : x ≠ 0)
    (hc : x ∈ closure (sector a b)) :
    phase x ∈ ((↑) : ℝ → Real.Angle) '' Icc a b := by
  have ht : ContinuousAt phase x := (Complex.continuousAt_arg_coe_angle (by simpa using hx)).comp chart.continuous.continuousAt
  have him : phase x ∈ closure (phase '' sector a b) := mem_closure_image ht hc
  refine closure_minimal ?_ (isCompact_Icc.image Real.Angle.continuous_coe).isClosed him
  rintro _ ⟨y, hy, rfl⟩
  exact image_mono Ioo_subset_Icc_self hy.2

theorem turn_image_sector (s a b : ℝ) : turn s '' sector a b = sector (s+a) (s+b) := by
  ext y
  obtain ⟨x, rfl⟩ := (turn s).surjective y
  rw [(turn s).injective.mem_set_image]
  constructor
  · rintro ⟨hx,t,ht,he⟩
    exact ⟨by simpa using hx, s+t, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      by rw [phase_turn s hx, Real.Angle.coe_add, he]⟩
  · rintro ⟨h,t,ht,he⟩
    have hx : x ≠ 0 := by simpa using h
    refine ⟨hx,t-s,⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    rw [phase_turn s hx] at he
    rw [Real.Angle.coe_sub, he]
    abel

theorem phase_fiber_null (t : ℝ) : volume {x : Plane | phase x = (t : Real.Angle)} = 0 := by
  let V := Submodule.span ℝ {ray t}
  have hV : V ≠ ⊤ := by
    intro he
    have hdim := finrank_span_singleton (K := ℝ) (v := ray t) (by
      intro hz
      simpa [hz] using norm_ray t)
    change Module.finrank ℝ V = 1 at hdim
    rw [he] at hdim
    simp [Plane] at hdim
  apply measure_mono_null (t := (V : Set Plane)) _ (Measure.addHaar_submodule volume V hV)
  intro x hx
  rw [eq_norm_smul_ray hx]
  exact V.smul_mem _ (Submodule.subset_span (by simp))

theorem angle_eq_phase {x y : Plane} (hx : x ≠ 0) (hy : y ≠ 0) :
    InnerProductGeometry.angle x y = |(phase y - phase x).toReal| := by
  have hxc : chart x ≠ 0 := by simpa using hx
  have hyc : chart y ≠ 0 := by simpa using hy
  rw [← chart.toLinearIsometry.angle_map x y]
  change InnerProductGeometry.angle (chart x) (chart y) = _
  rw [Complex.orientation.angle_eq_abs_oangle_toReal hxc hyc, Complex.oangle,
    Complex.arg_mul_coe_angle (by simpa using hxc) hyc, Complex.arg_conj_coe_angle]
  simp only [phase, sub_eq_add_neg, add_comm]

theorem wedge_subset {a h : ℝ} {x : Plane} (hx : x ≠ 0)
    (ha : InnerProductGeometry.angle x (ray a) < h) : x ∈ sector (a-h) (a+h) := by
  rw [InnerProductGeometry.angle_comm, angle_eq_phase (by
    intro he
    simpa [he] using norm_ray a) hx, phase_ray] at ha
  let d := (phase x - (a : Real.Angle)).toReal
  have hd : -h < d ∧ d < h := abs_lt.mp ha
  refine ⟨hx, a+d, ⟨by linarith [hd.1], by linarith [hd.2]⟩, ?_⟩
  dsimp [d]
  rw [Real.Angle.coe_toReal]
  abel

theorem ray_eq_of_coe {s t : ℝ} (h : (s : Real.Angle) = t) : ray s = ray t := by
  have he : Circle.exp s = Circle.exp t := congrArg Real.Angle.toCircle h
  unfold ray
  rw [he]

theorem ray_add_period (t : ℝ) (k : ℤ) : ray (t + k*(2*Real.pi)) = ray t := by
  apply ray_eq_of_coe
  rw [← zsmul_eq_mul, Real.Angle.coe_add, Real.Angle.coe_zsmul, Real.Angle.coe_two_pi,
    zsmul_zero, add_zero]

theorem sector_disjoint_of_intervals {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 2*Real.pi) (hc : 0 ≤ c) (hd : d ≤ 2*Real.pi)
    (h : Disjoint (Ioo a b) (Ioo c d)) : Disjoint (sector a b) (sector c d) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨_, s, hs, hxs⟩ ⟨_, t, ht, hxt⟩
  have hm {z : ℝ} (hl : 0 < z) (hu : z < 2*Real.pi) : z ∈ Ico 0 (0+2*Real.pi) := by
    exact ⟨hl.le, by simpa using hu⟩
  have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 2*Real.pi) (a := 0)
    (hm (ha.trans_lt hs.1) (hs.2.trans_le hb)) (hm (hc.trans_lt ht.1) (ht.2.trans_le hd))).mp
    (hxs.trans hxt.symm)
  exact Set.disjoint_left.mp h hs (he ▸ ht)

theorem sector_cover_ae {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (cover : ∀ t ∈ Icc 0 (2*Real.pi), ∃ i, t ∈ Icc (a i) (b i)) :
    ∀ᵐ x : Plane, x ∈ ⋃ i, sector (a i) (b i) := by
  have avoid (t : ℝ) : ∀ᵐ x : Plane, phase x ≠ (t : Real.Angle) := by
    exact ae_iff.mpr (by simpa only [not_not] using phase_fiber_null t)
  filter_upwards [ae_all_iff.mpr (fun i : ι => avoid (a i)),
    ae_all_iff.mpr (fun i : ι => avoid (b i)), volume.ae_ne (0 : Plane)] with x hlow hhigh hx
  have hall : phase x ∈ ((↑) : ℝ → Real.Angle) '' Ico 0 (0+2*Real.pi) := by
    exact (AddCircle.coe_image_Ico_eq (2*Real.pi) 0).symm ▸ mem_univ (phase x)
  obtain ⟨t, ht, he⟩ := hall
  obtain ⟨i, hi⟩ := cover t ⟨ht.1, by simpa using ht.2.le⟩
  refine mem_iUnion.mpr ⟨i, hx, t, ⟨hi.1.lt_of_ne ?_,hi.2.lt_of_ne ?_⟩,he⟩
  · rintro h
    exact hlow i (he.symm.trans (congrArg _ h.symm))
  · rintro h
    exact hhigh i (he.symm.trans (congrArg _ h))

noncomputable def dissection {ι : Type*} [Fintype ι] (a b w : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i + w i ≤ 2*Real.pi)
    (hb : ∀ i, 0 ≤ b i ∧ b i + w i ≤ 2*Real.pi)
    (da : Pairwise (Disjoint on fun i => Ioo (a i) (a i+w i)))
    (db : Pairwise (Disjoint on fun i => Ioo (b i) (b i+w i)))
    (ca : ∀ t ∈ Icc 0 (2*Real.pi), ∃ i, t ∈ Icc (a i) (a i+w i))
    (cb : ∀ t ∈ Icc 0 (2*Real.pi), ∃ i, t ∈ Icc (b i) (b i+w i)) : Dissection ι := by
  let e (i : ι) := (turn (b i-a i)).toAffineIsometryEquiv
  let S (i : ι) := sector (a i) (a i+w i)
  have imgs (i : ι) : e i '' S i = sector (b i) (b i+w i) := by
    change turn _ '' sector _ _ = _
    rw [turn_image_sector]
    congr 1 <;> ring
  have hca := sector_cover_ae a (fun i => a i+w i) ca
  refine ⟨S, e, fun _ => isOpen_sector .., fun i j h => sector_disjoint_of_intervals
    (ha i).1 (ha i).2 (ha j).1 (ha j).2 (da h), ?_, ?_, hca, ?_⟩
  · intro i j h
    change Disjoint (e i '' S i) (e j '' S j)
    rw [imgs, imgs]
    exact sector_disjoint_of_intervals (hb i).1 (hb i).2 (hb j).1 (hb j).2 (db h)
  · have hd : Dense (⋃ i, S i) := volume.dense_of_ae hca
    rw [← closure_iUnion_of_finite]
    exact hd.closure_eq
  · simpa only [imgs] using sector_cover_ae b (fun i => b i+w i) cb

end BlaschkeLebesgue.PlanarArcs

end

section

open Set Metric

open OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open scoped RealInnerProductSpace

namespace BlaschkeLebesgue.Circumcontacts

noncomputable def outerRadius (K : Set Plane) (c : Plane) : ℝ :=
  sSup ((dist c) '' K)

lemma radius_attained {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty) (c : Plane) :
    ∃ a ∈ K, dist c a = outerRadius K c ∧ ∀ y ∈ K, dist c y ≤ outerRadius K c := by
  have hc := hK.image (continuous_const.dist continuous_id : Continuous (dist c))
  obtain ⟨a, ha, he⟩ := hc.sSup_mem (hne.image _)
  exact ⟨a, ha, he, fun y hy => le_csSup hc.bddAbove ⟨y, hy, rfl⟩⟩

lemma outerRadius_continuous {K : Set Plane} (hK : IsCompact K) : Continuous (outerRadius K) :=
  hK.continuous_sSup (f := fun c y => dist c y) (continuous_fst.dist continuous_snd)

lemma inball_outer_bound {K : Set Plane} (hK : IsUnitWidthBody K) {c : Plane} {r : ℝ}
    (hr : 0 ≤ r) (hc : closedBall c r ⊆ K) : outerRadius K c ≤ 1-r := by
  have hne := hK.2.2.1.mono interior_subset
  obtain ⟨y, hy, hey, _⟩ := radius_attained hK.1 hne c
  rw [← hey]
  by_cases hd : dist c y = 0
  · rw [hd]
    linarith [admissible_radius_le_half hK hr hc]
  have hsub : closedBall c r ⊆ closedBall y 1 := fun z hz => dist_le_one hK (hc hz) hy
  linarith [radius_add_dist_le_of_subset hr (lt_of_le_of_ne dist_nonneg (Ne.symm hd)) hsub]

theorem common_center {K : Set Plane} (hK : IsUnitWidthBody K) :
    ∃ c ∈ K, outerRadius K c = 1 - inradius K ∧
      closedBall c (inradius K) ⊆ K ∧ K ⊆ closedBall c (1 - inradius K) ∧
      ∀ z ∈ K, outerRadius K c ≤ outerRadius K z := by
  have hn := hK.2.2.1.mono interior_subset
  obtain ⟨c, hc, hmin⟩ := hK.1.exists_isMinOn hn (outerRadius_continuous hK.1).continuousOn
  obtain ⟨a, ha, he, hmax⟩ := radius_attained hK.1 hn c
  have hR : outerRadius K c ≤ 1 := he ▸ dist_le_one hK hc ha
  have hball := ball_complement hK hmax
  have hrad : inradius K = 1 - outerRadius K c := by
    apply le_antisymm
    · apply csSup_le
      · exact ⟨0, le_rfl, c, by simpa using hc⟩
      · rintro r ⟨hr, z, hz⟩
        have hzK := hz (mem_closedBall_self hr)
        have hm : outerRadius K c ≤ outerRadius K z := hmin hzK
        have hbound : outerRadius K z ≤ 1-r := inball_outer_bound hK hr hz
        linarith only [hm,hbound]
    · exact le_csSup
        ⟨1/2, fun r ⟨hr,z,hz⟩ => admissible_radius_le_half hK hr hz⟩
        ⟨sub_nonneg.mpr hR, c, hball⟩
  refine ⟨c, hc, by linarith, hrad.symm ▸ hball, ?_, fun z hz => hmin hz⟩
  intro y hy
  change dist y c ≤ 1 - inradius K
  rw [dist_comm]
  linarith [hmax y hy]

theorem triangle_of_mem_hull {S : Set Plane} {x : Plane} (hx : x ∈ convexHull ℝ S) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, x ∈ convexHull ℝ ({a,b,c} : Set Plane) := by
  classical
  let F := Caratheodory.minCardFinsetOfMemConvexHull hx
  have hF : (F : Set Plane) ⊆ S := Caratheodory.minCardFinsetOfMemConvexHull_subseteq hx
  have hm : x ∈ convexHull ℝ (F : Set Plane) := Caratheodory.mem_minCardFinsetOfMemConvexHull hx
  have hn : F.Nonempty := Caratheodory.minCardFinsetOfMemConvexHull_nonempty hx
  have hd := (Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hx).card_le_finrank_succ
  have hdim := Submodule.finrank_le (vectorSpan ℝ (range ((↑) : F → Plane)))
  have hbound : F.card ≤ 3 := by
    change Fintype.card F ≤ _ at hd
    simpa [Plane] using hd.trans (Nat.add_le_add_right hdim 1)
  have choices : F.card = 1 ∨ F.card = 2 ∨ F.card = 3 := by
    have := Finset.card_pos.mpr hn
    omega
  rcases choices with h | h | h
  · obtain ⟨a, hfa⟩ := Finset.card_eq_one.mp h
    rw [hfa] at hF hm
    have ha : a ∈ S := hF (by simp)
    exact ⟨a,ha,a,ha,a,ha,by simpa using hm⟩
  · obtain ⟨a,b,_,hfab⟩ := Finset.card_eq_two.mp h
    rw [hfab] at hF hm
    exact ⟨a,hF (by simp),b,hF (by simp),b,hF (by simp),by simpa using hm⟩
  · obtain ⟨a,b,c,_,_,_,hfabc⟩ := Finset.card_eq_three.mp h
    rw [hfabc] at hF hm
    exact ⟨a,hF (by simp),b,hF (by simp),c,hF (by simp),by simpa using hm⟩

private lemma compact_join {S T : Set Plane} (hS : IsCompact S) (hT : IsCompact T) :
    IsCompact (convexJoin ℝ S T) := by
  let blend (p : ℝ × Plane × Plane) := (1-p.1) • p.2.1 + p.1 • p.2.2
  have hc : Continuous blend := by dsimp [blend]; fun_prop
  convert (isCompact_Icc.prod (hS.prod hT)).image hc using 1
  ext x
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, hx⟩ := mem_convexJoin.mp h
    rw [segment_eq_image] at hx
    obtain ⟨t,ht,he⟩ := hx
    exact ⟨(t,a,b), ⟨ht,ha,hb⟩,he⟩
  · rintro ⟨⟨t,a,b⟩,⟨ht,ha,hb⟩,rfl⟩
    apply mem_convexJoin.mpr
    refine ⟨a,ha,b,hb,?_⟩
    rw [segment_eq_image]
    exact ⟨t,ht,rfl⟩

theorem compact_planar_hull {S : Set Plane} (hS : IsCompact S) : IsCompact (convexHull ℝ S) := by
  suffices convexHull ℝ S = convexJoin ℝ S (convexJoin ℝ S S) by
    rw [this]; exact compact_join hS (compact_join hS hS)
  apply Subset.antisymm
  · intro x hx
    obtain ⟨a,ha,b,hb,c,hc,hm⟩ := triangle_of_mem_hull hx
    rw [← convexJoin_singleton_segment] at hm
    exact convexJoin_mono (singleton_subset_iff.mpr ha) (segment_subset_convexJoin hb hc) hm
  · intro x hx
    obtain ⟨a,ha,y,hy,hxy⟩ := mem_convexJoin.mp hx
    obtain ⟨b,hb,c,hc,hy'⟩ := mem_convexJoin.mp hy
    apply (convex_convexHull ℝ S).segment_subset (subset_convexHull ℝ S ha) _ hxy
    exact (convex_convexHull ℝ S).segment_subset (subset_convexHull ℝ S hb) (subset_convexHull ℝ S hc) hy'

theorem center_mem_contact_hull {K : Set Plane} (hK : IsCompact K) (hconv : Convex ℝ K)
    {c : Plane} (hc : c ∈ K) (hmin : ∀ z ∈ K, outerRadius K c ≤ outerRadius K z) :
    c ∈ convexHull ℝ {a ∈ K | dist c a = outerRadius K c} := by
  let R := outerRadius K c
  let C := {a ∈ K | dist c a = R}
  let H := convexHull ℝ C
  have hkn : K.Nonempty := ⟨c,hc⟩
  obtain ⟨a, ha, hed, hmax⟩ := radius_attained hK hkn c
  have hCn : C.Nonempty := ⟨a,ha,hed⟩
  have hC : IsCompact C := hK.inter_right (isClosed_eq (continuous_const.dist continuous_id) continuous_const)
  have hH : IsCompact H := compact_planar_hull hC
  have hHK : H ⊆ K := convexHull_min (fun x hx => hx.1) hconv
  change c ∈ H
  by_contra hn
  obtain ⟨q,hq,hnearest⟩ := exists_norm_eq_iInf_of_complete_convex (hCn.mono (subset_convexHull ℝ C))
    hH.isComplete (convex_convexHull ℝ C) c
  let d := q-c
  have hdn : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun e => hn (e ▸ hq)))
  have hdir (z) (hz : z ∈ C) : ‖d‖ ^ 2 ≤ inner ℝ (z-c) d := by
    have hproj := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ C) hq).mp
      hnearest z (subset_convexHull ℝ C hz)
    rw [show c-q = -d by dsimp [d]; abel, inner_neg_left, ← real_inner_comm d (z-q)] at hproj
    rw [show z-c = z-q+d by dsimp [d]; abel, inner_add_left, real_inner_self_eq_norm_sq]
    linarith
  let B := {z ∈ K | inner ℝ (z-c) d ≤ ‖d‖^2/2}
  have hB : IsCompact B := hK.inter_right (isClosed_le
    (show Continuous (fun z : Plane => inner ℝ (z - c) d) by fun_prop) continuous_const)
  have hcB : c ∈ B := ⟨hc, by simp only [sub_self, inner_zero_left]; positivity⟩
  obtain ⟨b,hb,heB,hBm⟩ := radius_attained hB ⟨c,hcB⟩ c
  have hbR : outerRadius B c < R := by
    have hbK := hmax b hb.1
    rw [heB] at hbK
    apply lt_of_le_of_ne hbK
    intro he
    have hbc : b ∈ C := ⟨hb.1, heB.trans he⟩
    have hp := hdir b hbc
    nlinarith only [hp, hb.2, sq_pos_of_pos hdn]
  let t := min (1/2 : ℝ) ((R-outerRadius B c)/(2*‖d‖))
  have ht : 0 < t := lt_min (by norm_num) (div_pos (sub_pos.mpr hbR) (by positivity))
  have ht1 : t ≤ (1:ℝ)/2 := min_le_left _ _
  have htd : t*‖d‖ < R - outerRadius B c := by
    have hbnd : t ≤ (R-outerRadius B c)/(2*‖d‖) := min_le_right _ _
    have hh := (le_div_iff₀ (show 0 < 2*‖d‖ by positivity)).mp hbnd
    nlinarith only [hh, hbR]
  let z := c+t • d
  have hzK : z ∈ K := by
    have he : z = (1-t) • c + t • q := by dsimp [z,d]; module
    rw [he]
    exact hconv hc (hHK hq) (by linarith) ht.le (by ring)
  obtain ⟨y,hy,hyfar,_⟩ := radius_attained hK hkn z
  have hyR : R ≤ dist z y := hyfar ▸ hmin z hzK
  by_cases hyB : y ∈ B
  · have hzdist : dist z c = t*‖d‖ := by
      rw [dist_eq_norm, show z-c = t • d by dsimp [z]; abel, norm_smul_of_nonneg ht.le]
    linarith only [hyR, dist_triangle z c y, hzdist, hBm y hyB, htd]
  · have hdpos : ‖d‖^2/2 < inner ℝ (y-c) d := lt_of_not_ge (fun e => hyB ⟨hy,e⟩)
    have hsq : dist z y ^ 2 = dist c y ^ 2 + t^2*‖d‖^2 - 2*t*inner ℝ (y-c) d := by
      rw [dist_comm z y, dist_eq_norm, dist_comm c y, dist_eq_norm,
        show y-z = y-c-t • d by dsimp [z]; abel, norm_sub_square,
        norm_smul_of_nonneg ht.le, real_inner_smul_right]
      ring
    have hstrict : t ^ 2 * ‖d‖^2 < 2*t*inner ℝ (y-c) d := by
      have hA : t * ‖d‖^2 ≤ ‖d‖^2 := by
        nlinarith only [mul_nonneg (show 0 ≤ 1-t by linarith) (sq_nonneg ‖d‖)]
      have : t*‖d‖^2 < 2*inner ℝ (y-c) d := by linarith
      nlinarith only [mul_lt_mul_of_pos_left this ht]
    have hy1 : dist c y ≤ R := hmax y hy
    have hsq' := sq_le_sq' (by linarith [dist_nonneg (x:=c) (y:=y)] : -dist z y ≤ dist c y)
      (le_trans hy1 hyR)
    linarith only [hsq,hsq',hstrict]

theorem common_center_contacts {K : Set Plane} (hK : IsUnitWidthBody K) :
    ∃ c ∈ K, closedBall c (inradius K) ⊆ K ∧ K ⊆ closedBall c (1-inradius K) ∧
      ∃ a ∈ K, ∃ b ∈ K, ∃ e ∈ K,
        dist c a = 1-inradius K ∧ dist c b = 1-inradius K ∧ dist c e = 1-inradius K ∧
        c ∈ convexHull ℝ ({a,b,e} : Set Plane) := by
  obtain ⟨c,hc,hR,hin,hout,hmin⟩ := common_center hK
  obtain ⟨a,ha,b,hb,e,he,hmem⟩ := triangle_of_mem_hull
    (center_mem_contact_hull hK.1 hK.2.1 hc hmin)
  exact ⟨c,hc,hin,hout,a,ha.1,b,hb.1,e,he.1,ha.2.trans hR,hb.2.trans hR,he.2.trans hR,hmem⟩

theorem normalized_contacts {K : Set Plane} (hK : IsUnitWidthBody K) :
    ∃ c ∈ K, closedBall c (inradius K) ⊆ K ∧ K ⊆ closedBall c (1-inradius K) ∧
    ∃ u : Fin 3 → Plane, (∀ i, ‖u i‖ = 1) ∧ 0 ∈ convexHull ℝ (range u) ∧
      (∀ i j, (1-inradius K) * dist (u i) (u j) ≤ 1) ∧
      (∀ i, c + (1-inradius K) • u i ∈ K) := by
  obtain ⟨c,hc,hin,hout,a,ha,b,hb,e,he,hda,hdb,hde,hmem⟩ := common_center_contacts hK
  let R := 1 - inradius K
  have hp : 0 < R := by dsimp [R]; linarith [inradius_le_half hK]
  let v : Fin 3 → Plane := ![a,b,e]
  let f (x : Plane) := R⁻¹ • (x-c)
  let u := f ∘ v
  have hv (i : Fin 3) : v i ∈ K := by fin_cases i <;> simp_all [v]
  have hd (i : Fin 3) : dist c (v i) = R := by fin_cases i <;> simp_all [v,R]
  have hu (i : Fin 3) : ‖u i‖ = 1 := by
    change ‖R⁻¹ • (v i - c)‖ = 1
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hp.le), ← dist_eq_norm, dist_comm, hd,
      inv_mul_cancel₀ hp.ne']
  have hap (i : Fin 3) : c + R • u i = v i := by
    change c + R • R⁻¹ • (v i-c) = v i
    rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
    abel
  have hset : range v = ({a,b,e} : Set Plane) := by ext y; simp [v]; tauto
  have hpre : convexHull ℝ (range v) ⊆ f ⁻¹' convexHull ℝ (range u) := by
    apply convexHull_min
    · rintro _ ⟨i,rfl⟩
      exact subset_convexHull ℝ _ ⟨i,rfl⟩
    · intro x hx y hy s t hs ht hst
      have hblend : f (s • x + t • y) = s • f x + t • f y := by
        dsimp [f]
        have heq : s • x + t • y - c = s • (x-c) + t • (y-c) := by
          have H : s • c + t • c = c := by rw [← add_smul, hst, one_smul]
          rw [smul_sub, smul_sub]
          calc
            s • x + t • y - c = s • x + t • y - (s • c + t • c) := by rw [H]
            _ = _ := by abel
        rw [heq, smul_add, smul_comm R⁻¹ s, smul_comm R⁻¹ t]
      change f (s • x + t • y) ∈ convexHull ℝ (range u)
      rw [hblend]
      exact (convex_convexHull ℝ (range u)) hx hy hs ht hst
  refine ⟨c,hc,hin,hout,u,hu,?_,?_,fun i => hap i ▸ hv i⟩
  · have h := hpre (hset.symm ▸ hmem)
    simpa [f] using h
  · intro i j
    have heq : R*dist (u i) (u j) = dist (v i) (v j) := by
      rw [← hap i, ← hap j, dist_add_left, dist_eq_norm, dist_eq_norm,
        ← smul_sub, norm_smul_of_nonneg hp.le]
    exact heq.trans_le (dist_le_one hK (hv i) (hv j))

private lemma midpoint_le_on_chord {a b y : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hy : y ∈ segment ℝ a b) : ‖a+b‖ ≤ 2*‖y‖ := by
  obtain ⟨s,t,_,_,hst,rfl⟩ := hy
  have heq : inner ℝ (a+b) a = inner ℝ (a+b) b := by
    rw [inner_add_left, inner_add_left, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, ha, hb, real_inner_comm a b]
    ring
  have ht : inner ℝ (a+b) (s • a+t • b) = inner ℝ (a+b) b := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, heq,
      ← add_mul, hst, one_mul]
  have hsq := real_inner_self_eq_norm_sq (a+b)
  rw [inner_add_right, heq] at hsq
  have hle := real_inner_le_norm (a+b) (s • a+t • b)
  rw [ht] at hle
  by_cases hz : ‖a+b‖ = 0
  · rw [hz]; positivity
  · exact le_of_mul_le_mul_left (a:=‖a+b‖) (by nlinarith only [hle, hsq])
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))

private lemma opposite_on_chord {a b e : Plane} (he : ‖e‖ = 1)
    (h0 : 0 ∈ convexHull ℝ ({e,a,b} : Set Plane)) :
    ∃ y ∈ segment ℝ a b, ‖y‖ = -inner ℝ e y := by
  rw [← convexJoin_singleton_segment] at h0
  obtain ⟨e',he',y,hy,s,t,hs,ht,hst,hz⟩ := mem_convexJoin.mp h0
  have he'e : e' = e := he'
  subst e'
  have ht0 : t ≠ 0 := by
    rintro rfl
    have hs1 : s = 1 := by linarith
    rw [hs1,one_smul,zero_smul,add_zero] at hz
    simp [hz] at he
  have hneg : t • y = -(s • e) := by
    calc t • y = (s • e + t • y) - s • e := by abel
         _ = _ := by rw [hz, zero_sub]
  have hnorm := congrArg norm hneg
  simp only [norm_neg,norm_smul_of_nonneg hs,norm_smul_of_nonneg ht,he,mul_one] at hnorm
  have hinner := congrArg (fun w => inner ℝ e w) hneg
  simp only [inner_neg_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he,
    one_pow,mul_one] at hinner
  exact ⟨y,hy,(mul_left_cancel₀ ht0 (by linarith : t * ‖y‖ = t * (-inner ℝ e y)))⟩

theorem pair_protection {u : Fin 3 → Plane} (hu : ∀ i, ‖u i‖ = 1)
    (h0 : 0 ∈ convexHull ℝ (range u)) {R : ℝ} (hR : 0 < R)
    (hd : ∀ i j, R * dist (u i) (u j) ≤ 1) {i j : Fin 3} (hij : i ≠ j) :
    ‖u i + u j‖ ≤ 2 * (1 / (2*R^2) - 1) := by
  let κ := 1 / (2*R^2) - 1
  have hdot (m n : Fin 3) : -κ ≤ inner ℝ (u m) (u n) := by
    have hdist : dist (u m) (u n) ≤ 1/R :=
      (le_div_iff₀ hR).mpr (by simpa [mul_comm] using hd m n)
    have hs : dist (u m) (u n) ^ 2 ≤ (1/R)^2 := by gcongr
    have hv := norm_sub_square (u m) (u n)
    rw [← dist_eq_norm,hu,hu] at hv
    have hpow : (1/R)^2 = 2*(1/(2*R^2)) := by field_simp
    dsimp [κ]
    linarith
  have hthird : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, ∀ m : Fin 3, m=k ∨ m=i ∨ m=j := by decide
  obtain ⟨k,hk⟩ := hthird i j hij
  have hsub : range u ⊆ ({u k,u i,u j} : Set Plane) := by
    rintro _ ⟨n,rfl⟩
    rcases hk n with rfl | rfl | rfl <;> simp
  obtain ⟨y,hy,hyop⟩ := opposite_on_chord (hu k) (convexHull_mono hsub h0)
  have hmid := midpoint_le_on_chord (hu i) (hu j) hy
  have hyb : -κ ≤ inner ℝ (u k) y := by
    obtain ⟨s,t,hs,ht,hst,rfl⟩ := hy
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    calc -κ = s*(-κ) + t*(-κ) := by rw [← add_mul,hst,one_mul]
         _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hdot k i) hs)
           (mul_le_mul_of_nonneg_left (hdot k j) ht)
  change ‖u i + u j‖ ≤ 2*κ
  linarith

def unitBallCap (r : ℝ) (u : Plane) : Set Plane :=
  {x | ∀ z : Plane, closedBall 0 r ⊆ closedBall z 1 →
    (1-r) • u ∈ closedBall z 1 → x ∈ closedBall z 1}

theorem cap_outer_direction {r t : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (ht : r < t)
    {u n : Plane} (hu : ‖u‖=1) (hn : ‖n‖=1) (hx : t • n ∈ unitBallCap r u) :
    1/(2*(1-r)^2)-1 < inner ℝ n u := by
  let R := 1-r
  have hR : 0 < R := sub_pos.mpr hr1
  have ht0 := hr.trans_lt ht
  by_contra! h
  have hden : 0 < 2*R^2 := by positivity
  have hineq : (inner ℝ n u + 1) * (2*R^2) ≤ 1 := by
    apply (le_div_iff₀ hden).mp
    dsimp [R]; linarith
  let z := -(R • n)
  have hz : dist (0:Plane) z = R := by
    simp [z,norm_smul_of_nonneg hR.le,hn]
  have hinc : closedBall (0:Plane) r ⊆ closedBall z 1 := by
    intro w hw
    have h0 : dist w 0 ≤ r := hw
    change dist w z ≤ 1
    linarith [dist_triangle w 0 z, show r+R=1 by dsimp[R]; ring]
  have hap : R • u ∈ closedBall z 1 := by
    change dist (R • u) (-(R • n)) ≤ 1
    rw [dist_eq_norm, sub_neg_eq_add, ← smul_add, norm_smul_of_nonneg hR.le]
    have hsq : (R*‖u+n‖)^2 ≤ (1:ℝ)^2 := by
      rw [mul_pow, norm_add_sq_real, hu, hn, real_inner_comm n u]
      nlinarith only [hineq]
    exact (sq_le_sq₀ (mul_nonneg hR.le (norm_nonneg _)) zero_le_one).mp hsq
  have hbad := hx z hinc hap
  change dist (t • n) (-(R • n)) ≤ 1 at hbad
  rw [dist_eq_norm,sub_neg_eq_add,← add_smul,norm_smul_of_nonneg (add_nonneg ht0.le hR.le), hn, mul_one] at hbad
  dsimp [R] at hbad
  linarith

theorem contact_directions_injective {u : Fin 3 → Plane} (hu : ∀ i, ‖u i‖ = 1)
    (h0 : 0 ∈ convexHull ℝ (range u)) {R : ℝ} (hR : 1/2 < R)
    (hd : ∀ i j, R * dist (u i) (u j) ≤ 1) : Function.Injective u := by
  intro i j heq
  by_contra hij
  have hp : 0 < R := by linarith
  have h := pair_protection hu h0 hp hd hij
  rw [heq,← two_smul ℝ (u j),norm_smul_of_nonneg (by norm_num : (0:ℝ)≤2),hu, mul_one] at h
  have hn : 2 ≤ 1/(2*R^2) := by linarith
  have hh := (le_div_iff₀ (show 0 < 2*R^2 by positivity)).mp hn
  nlinarith only [hh,mul_pos (show 0 < R-1/2 by linarith) (show 0 < R+1/2 by linarith)]

end BlaschkeLebesgue.Circumcontacts

end

section

open Set Metric OMA.S_arxiv_2011_07244

open OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.Circumcontacts

namespace BlaschkeLebesgue.Caps

def IsEquilateralFrame (a : Fin 3 → Plane) : Prop :=
  (∀ i, ‖a i‖ = 1) ∧ (∀ i j, i ≠ j → dist (a i) (a j) = Real.sqrt 3)

def radialCaps (r : ℝ) (u : Fin 3 → Plane) : Set Plane :=
  capBody 0 r (fun i => (1 - r) • u i)

theorem preimage_capBody (e : Plane ≃ᵃⁱ[ℝ] Plane) (c : Plane) (r : ℝ) (a : Fin 3 → Plane) :
    e ⁻¹' capBody (e c) r (fun i => e (a i)) = capBody c r a := by
  have hsub (x z : Plane) (s t : ℝ) :
      closedBall (e x) s ⊆ closedBall (e z) t ↔ closedBall x s ⊆ closedBall z t := by
    change closedBall (e.toIsometryEquiv x) s ⊆ closedBall (e.toIsometryEquiv z) t ↔ _
    rw [← e.toIsometryEquiv.image_closedBall x, ← e.toIsometryEquiv.image_closedBall z]
    exact image_subset_image_iff e.injective
  ext x
  simp only [Set.mem_preimage, capBody, mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨i, h⟩
    refine ⟨i, fun z hz ha => ?_⟩
    have he := h (e z) ((hsub _ _ _ _).mpr hz) (by simpa [mem_closedBall] using ha)
    simpa [mem_closedBall] using he
  · intro hx
    obtain ⟨i, hi⟩ := hx
    refine ⟨i, ?_⟩
    intro z hz ha
    obtain ⟨z, rfl⟩ := e.surjective z
    have hb := hi z ((hsub _ _ _ _).mp hz) (by simpa [mem_closedBall] using ha)
    simpa [mem_closedBall] using hb

theorem eigenvalue_le_radialCaps {K : Set Plane} (hK : IsUnitWidthBody K)
    {c : Plane} {r : ℝ} (hr : 0 < r) (u : Fin 3 → Plane)
    (hc : closedBall c r ⊆ K) (hu : ∀ i, c + (1-r) • u i ∈ K) (p : ℝ) :
    firstEigenvalue K p ≤ firstEigenvalue (radialCaps r u) p := by
  let e := AffineIsometryEquiv.vaddConst (𝕜 := ℝ) c
  let a := fun i => (1-r) • u i
  have ht := eigenvalue_le_inscribed_caps hK hr hc hu p
  have hpre := preimage_capBody e 0 r a
  have hval := eigenvalue_preimage_rigid (capBody (e 0) r (fun i => e (a i))) e p
  rw [hpre] at hval
  dsimp [e, a] at hval
  simp only [zero_add] at hval
  exact ht.trans_eq (by simpa only [radialCaps, add_comm c] using hval.symm)

theorem exists_equilateral_frame : ∃ u : Fin 3 → Plane, IsEquilateralFrame u := by
  let u : Fin 3 → Plane := ![WithLp.toLp 2 ![(1:ℝ),0],
    WithLp.toLp 2 ![-(1/2:ℝ),Real.sqrt 3/2], WithLp.toLp 2 ![-(1/2:ℝ),-(Real.sqrt 3/2)]]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨u, ?_, ?_⟩
  · intro i
    fin_cases i <;> rw [EuclideanSpace.norm_eq] <;>
      simp [u, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] <;>
      norm_num <;> nlinarith
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals
      rw [EuclideanSpace.dist_eq]
      congr 1
      norm_num [u, Fin.sum_univ_two, Real.dist_eq, sq_abs] <;> nlinarith

theorem minRadius_pos : 0 < 1 - 1 / Real.sqrt 3 := by
  have hs : 1 < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
  exact sub_pos.mpr ((div_lt_iff₀ (by positivity)).2 (by linarith))

theorem frame_at_minRadius {u : Fin 3 → Plane} (hu : ∀ i, ‖u i‖ = 1)
    (h0 : 0 ∈ convexHull ℝ (range u))
    (hd : ∀ i j, (1 / Real.sqrt 3) * dist (u i) (u j) ≤ 1) :
    IsEquilateralFrame u := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hr : (1 / Real.sqrt 3)^2 = 1 / 3 := by norm_num [div_pow, hs]
  refine ⟨hu, fun i j hij => ?_⟩
  have hsum := pair_protection hu h0 (by positivity : 0 < 1 / Real.sqrt 3) hd hij
  rw [hr] at hsum
  norm_num at hsum
  have hupper : dist (u i) (u j) ≤ Real.sqrt 3 := by
    have hdiv : dist (u i) (u j) / Real.sqrt 3 ≤ 1 := by
      simpa only [div_eq_mul_inv, one_mul, mul_comm] using hd i j
    simpa using (div_le_iff₀ (by positivity)).mp hdiv
  apply le_antisymm hupper
  have hadd := norm_add_sq_real (u i) (u j)
  have hsub := norm_sub_sq_real (u i) (u j)
  rw [hu, hu] at hadd hsub
  rw [← dist_eq_norm] at hsub
  have hsum2 : ‖u i + u j‖ ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (norm_nonneg (u i + u j)) (sub_nonneg.mpr hsum)]
  nlinarith [dist_nonneg (x := u i) (y := u j), Real.sqrt_nonneg 3]

theorem comparison_at_minRadius {K : Set Plane} (hK : IsUnitWidthBody K)
    (hr : inradius K = 1 - 1 / Real.sqrt 3) (p : ℝ) :
    ∃ u, IsEquilateralFrame u ∧
      firstEigenvalue K p ≤ firstEigenvalue (radialCaps (inradius K) u) p := by
  obtain ⟨c, _, hb, _, u, hu, h0, hd, ha⟩ := normalized_contacts hK
  refine ⟨u, frame_at_minRadius hu h0 ?_, eigenvalue_le_radialCaps hK
    (hr ▸ minRadius_pos) u hb ha p⟩
  simpa only [hr, sub_sub_cancel] using hd

theorem comparison_at_half {K : Set Plane} (hK : IsUnitWidthBody K)
    (hr : inradius K = 1 / 2) (p : ℝ) :
    ∃ u, IsEquilateralFrame u ∧
      firstEigenvalue K p ≤ firstEigenvalue (radialCaps (inradius K) u) p := by
  obtain ⟨c, _, hb, _⟩ := normalized_contacts hK
  obtain ⟨u, hu⟩ := exists_equilateral_frame
  refine ⟨u, hu, eigenvalue_le_radialCaps hK (by rw [hr]; norm_num) u hb ?_ p⟩
  intro i
  apply hb
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu.1 i, hr]
  norm_num

def AngularBalancing : Prop :=
  ∀ r : ℝ, 1 - 1 / Real.sqrt 3 < r → r < 1 / 2 →
  ∀ u : Fin 3 → Plane, (∀ i, ‖u i‖ = 1) → 0 ∈ convexHull ℝ (range u) →
    (∀ i j, (1-r) * dist (u i) (u j) ≤ 1) →
    ∀ p : ℝ, 1 < p → ∃ v, IsEquilateralFrame v ∧
      firstEigenvalue (radialCaps r u) p ≤ firstEigenvalue (radialCaps r v) p

theorem H1_of_angular_balancing (h : AngularBalancing) : H1 := by
  intro K hK p hp
  have bounds := sharp_inradius_bounds hK
  have result : ∃ u, IsEquilateralFrame u ∧
      firstEigenvalue K p ≤ firstEigenvalue (radialCaps (inradius K) u) p := by
    rcases eq_or_lt_of_le bounds.1 with he | hlo
    · exact comparison_at_minRadius hK he.symm p
    rcases eq_or_lt_of_le bounds.2 with he | hhi
    · exact comparison_at_half hK he p
    obtain ⟨c, _, hb, _, u, hu, h0, hd, ha⟩ := normalized_contacts hK
    obtain ⟨v, hv, hcomp⟩ := h _ hlo hhi u hu h0 hd p hp
    exact ⟨v, hv, (eigenvalue_le_radialCaps hK (minRadius_pos.trans hlo) u hb ha p).trans hcomp⟩
  obtain ⟨u, hu, hcomp⟩ := result
  exact ⟨u, hu.1, hu.2, hcomp⟩

end BlaschkeLebesgue.Caps

end

section

open MeasureTheory Set Filter Topology

open scoped ContDiff

open OMA.S_arxiv_2011_07244

namespace BlaschkeLebesgue.SymmetricTrials

variable {ι : Type*} [Fintype ι]

noncomputable def powerMean (p ε : ℝ) (y : ι → ℝ) : ℝ :=
  (∑ i, (y i ^ 2 + ε ^ 2) ^ (p / 2)) ^ (1 / p) -
    (∑ _i : ι, (0 ^ 2 + ε ^ 2) ^ (p / 2)) ^ (1 / p)

@[simp] lemma powerMean_zero (p ε : ℝ) : powerMean p ε (0 : ι → ℝ) = 0 := by
  simp [powerMean]

lemma powerMean_nonneg {p : ℝ} (hp : 0 ≤ p) (ε : ℝ) (y : ι → ℝ) : 0 ≤ powerMean p ε y := by
  unfold powerMean
  apply sub_nonneg.2
  apply Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _)
    (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  nlinarith [sq_nonneg (y i)]

lemma powerMean_perm (p ε : ℝ) (y : ι → ℝ) (σ : Equiv.Perm ι) :
    powerMean p ε (y ∘ σ) = powerMean p ε y := by
  unfold powerMean
  rw [show (∑ i, ((y ∘ σ) i ^ 2 + ε ^ 2) ^ (p / 2)) =
    ∑ i, (y i ^ 2 + ε ^ 2) ^ (p / 2) from Equiv.sum_comp σ (fun i => (y i ^ 2 + ε ^ 2) ^ (p / 2))]

lemma continuous_powerMean {X : Type*} [TopologicalSpace X] {p : ℝ} (hp : 0 < p)
    {ε : X → ℝ} (hε : Continuous ε) {y : ι → X → ℝ} (hy : ∀ i, Continuous (y i)) :
    Continuous (fun x => powerMean p (ε x) (fun i => y i x)) := by
  unfold powerMean
  apply Continuous.sub
  · exact (continuous_finsetSum _ fun i _ => ((hy i).pow 2 |>.add (hε.pow 2)).rpow_const
      (fun _ => Or.inr (by positivity))).rpow_const (fun _ => Or.inr (by positivity))
  · exact (continuous_finsetSum _ fun _ _ => (continuous_const.add (hε.pow 2)).rpow_const
      (fun _ => Or.inr (by positivity))).rpow_const (fun _ => Or.inr (by positivity))

lemma contDiff_powerMean [Nonempty ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℝ) {ε : ℝ} (hε : 0 < ε) {f : ι → E → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x => powerMean p ε (fun i => f i x)) := by
  unfold powerMean
  apply ContDiff.sub _ contDiff_const
  apply ContDiff.rpow_const_of_ne
  · exact ContDiff.sum (fun i _ => (((hf i).pow 2).add contDiff_const).rpow_const_of_ne
      (fun x => by positivity))
  · intro x
    exact (Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos
      (by positivity : 0 < f i x ^ 2 + ε ^ 2) _) Finset.univ_nonempty).ne'

private lemma powerMean_as_norm {p : ℝ} (hp : 0 < p) (ε : ℝ) (y : ι → ℝ) :
    powerMean p ε y =
      ‖WithLp.toLp (ENNReal.ofReal p) (fun i => (⟨y i,ε⟩ : ℂ))‖ -
      ‖WithLp.toLp (ENNReal.ofReal p) (fun _ : ι => (⟨0,ε⟩ : ℂ))‖ := by
  have hpr := ENNReal.toReal_ofReal hp.le
  have hpow (s : ℝ) : ‖(⟨s, ε⟩ : ℂ)‖ ^ p = (s ^ 2 + ε ^ 2) ^ (p/2) := by
    rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_rpow, ← Real.rpow_mul (show 0 ≤ s*s+ε*ε by nlinarith [sq_nonneg s, sq_nonneg ε])]
    congr 1 <;> ring
  simp only [powerMean, PiLp.norm_eq_sum (by rwa [hpr] : 0 < (ENNReal.ofReal p).toReal),
    hpr, hpow]

private lemma powerMean_lipschitz {p : ℝ} (hp : 1 < p) (ε : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    LipschitzWith 1 (fun y : PiLp (ENNReal.ofReal p) (fun _ : ι => ℝ) => powerMean p ε y.ofLp) := by
  have hp0 : 0 < p := by linarith
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [NNReal.coe_one, one_mul, Real.dist_eq, powerMean_as_norm hp0, powerMean_as_norm hp0,
    sub_sub_sub_cancel_right]
  apply (abs_norm_sub_norm_le _ _).trans_eq
  rw [← dist_eq_norm, PiLp.dist_eq_sum (by rwa [ENNReal.toReal_ofReal hp0.le]), PiLp.dist_eq_sum (by rwa [ENNReal.toReal_ofReal hp0.le])]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hxy : (⟨x.ofLp i, ε⟩ : ℂ) - ⟨y.ofLp i, ε⟩ = ↑(x.ofLp i - y.ofLp i) := by
    apply Complex.ext <;> simp
  simp only [dist_eq_norm, hxy, Complex.norm_real]

theorem fderiv_powerMean_energy [Nonempty ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → E → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) {p ε : ℝ}
    (hp : 1 < p) (hε : 0 < ε) (x : E) :
    ‖fderiv ℝ (fun y => powerMean p ε (fun i => f i y)) x‖ ^ p ≤
      ∑ i, ‖fderiv ℝ (f i) x‖ ^ p := by
  let q := ENNReal.ofReal p
  have hp0 : 0 < p := by linarith
  have hq : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  have : Fact (1 ≤ q) := ⟨(ENNReal.one_le_ofReal.mpr hp.le)⟩
  let Φ (y : PiLp q (fun _ : ι => ℝ)) := powerMean p ε y.ofLp
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_powerMean p hε (fun i => (PiLp.proj q (𝕜 := ℝ) (fun _ : ι => ℝ) i).contDiff)
  let F (y : E) := WithLp.toLp q (fun i => f i y)
  let D := (PiLp.continuousLinearEquiv q ℝ (fun _ : ι => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => fderiv ℝ (f i) x))
  have hF : HasFDerivAt F D x := (PiLp.hasFDerivAt_toLp q _).comp x
    (hasFDerivAt_pi.mpr fun i => ((hf i).differentiable (by simp) x).hasFDerivAt)
  have hD : ‖D‖ ≤ (∑ i, ‖fderiv ℝ (f i) x‖ ^ p) ^ (1/p) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [PiLp.norm_eq_sum (by rwa [hq] : 0 < q.toReal), hq]
    have hv : ‖v‖ = (‖v‖ ^ p) ^ (1/p) := by
      rw [one_div, Real.rpow_rpow_inv (norm_nonneg _) hp0.ne']
    rw [hv]
    rw [← Real.mul_rpow (by positivity) (by positivity), Finset.sum_mul]
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    change ‖fderiv ℝ (f i) x v‖ ^ p ≤ _
    rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) ((fderiv ℝ (f i) x).le_opNorm v) hp0.le
  change ‖fderiv ℝ (Φ ∘ F) x‖ ^ p ≤ _
  rw [fderiv_comp x (hΦ.differentiable (by simp) _) hF.differentiableAt, hF.fderiv]
  have h1 : ‖fderiv ℝ Φ (F x)‖ ≤ 1 := by
    simpa only [NNReal.coe_one] using norm_fderiv_le_of_lipschitz ℝ (x₀ := F x) (powerMean_lipschitz hp ε)
  apply (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (by positivity) hp0).mp
  rw [← one_div]
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (by simpa using hD)))

private lemma powerMean_vanishes_outside {X : Type*} [TopologicalSpace X] (f : ι → X → ℝ)
    (p ε : ℝ) {x : X} (hx : x ∉ ⋃ i, tsupport (f i)) :
    powerMean p ε (fun i => f i x) = 0 := by
  have h : (fun i => f i x) = 0 := funext fun i =>
    image_eq_zero_of_notMem_tsupport (fun hi => hx (mem_iUnion.mpr ⟨i, hi⟩))
  rw [h, powerMean_zero]

theorem tsupport_powerMean_subset {X : Type*} [TopologicalSpace X] (f : ι → X → ℝ) (p ε : ℝ) :
    tsupport (fun x => powerMean p ε (fun i => f i x)) ⊆ ⋃ i, tsupport (f i) := by
  apply closure_minimal _ (isClosed_iUnion_of_finite fun _ => isClosed_tsupport _)
  intro x hx
  by_contra h
  exact hx (powerMean_vanishes_outside f p ε h)

private lemma powerMean_zero_parameter {p : ℝ} (hp : 0 < p) (y : ι → ℝ) :
    |powerMean p 0 y| ^ p = ∑ i, |y i| ^ p := by
  have h1 (a : ℝ) : (a^2)^(p/2) = |a|^p := by
    rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; ring
  simp only [powerMean, zero_pow (by decide : 2 ≠ 0), add_zero, h1,
    Real.zero_rpow (by positivity : p/2 ≠ 0), Finset.sum_const_zero, Real.zero_rpow (by positivity : p⁻¹ ≠ 0),
    sub_zero, abs_of_nonneg (Real.rpow_nonneg (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)) _),
    one_div, Real.rpow_inv_rpow (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)) hp.ne']

theorem tendsto_powerMean_mass {f : ι → Plane → ℝ} (hf : ∀ i, Continuous (f i))
    (hc : ∀ i, HasCompactSupport (f i)) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun ε : ℝ => ∫ x, |powerMean p ε (fun i => f i x)| ^ p) (𝓝 0)
      (𝓝 (∑ i, ∫ x, |f i x| ^ p)) := by
  let k := ⋃ i, tsupport (f i)
  have hcompact : IsCompact k := isCompact_iUnion hc
  have H : ContinuousOn (fun ε : ℝ => ∫ x, |powerMean p ε (fun i => f i x)| ^ p) univ := by
    apply continuousOn_integral_of_compact_support (k := k) hcompact
    · exact ((continuous_powerMean hp continuous_fst (fun i => (hf i).comp continuous_snd)).abs.rpow_const
        (fun _ => Or.inr hp.le)).continuousOn
    · intro ε x _ hx
      simp [powerMean_vanishes_outside f p ε hx, Real.zero_rpow hp.ne']
  have hI := continuousOn_univ.mp H |>.continuousAt (x := 0) |>.tendsto
  simpa only [powerMean_zero_parameter hp, integral_finsetSum _ (fun i _ =>
     ((hf i).abs.rpow_const (fun _ => Or.inr hp.le)).integrable_of_hasCompactSupport
       ((hc i).abs.rpow_const hp.ne'))] using hI

theorem powerMean_energy_le [Nonempty ι] {f : ι → Plane → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hc : ∀ i, HasCompactSupport (f i)) {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) :
    (∫ x, ‖fderiv ℝ (fun y => powerMean p ε (fun i => f i y)) x‖ ^ p) ≤
      ∑ i, ∫ x, ‖fderiv ℝ (f i) x‖ ^ p := by
  have hp0 : 0 < p := by linarith
  have intpow {g : Plane → ℝ} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
      Integrable (fun x => ‖fderiv ℝ g x‖ ^ p) := by
    exact ((hg.continuous_fderiv (by simp)).norm.rpow_const fun _ => Or.inr hp0.le
      ).integrable_of_hasCompactSupport ((hs.fderiv ℝ).norm.rpow_const hp0.ne')
  have hs : HasCompactSupport (fun y => powerMean p ε (fun i => f i y)) :=
    (isCompact_iUnion hc).of_isClosed_subset (isClosed_tsupport _) (tsupport_powerMean_subset f p ε)
  rw [← integral_finsetSum _ (fun i _ => intpow (hf i) (hc i))]
  exact integral_mono (intpow (contDiff_powerMean p hε hf) hs)
    (integrable_finsetSum _ fun i _ => intpow (hf i) (hc i)) (fderiv_powerMean_energy hf hp hε)

private lemma test_mass_pos {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hne : f ≠ 0) {p : ℝ} (hp : 0 < p) : 0 < ∫ x, |f x| ^ p := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  change f x ≠ 0 at hx
  exact (hf.continuous.abs.rpow_const (fun _ => Or.inr hp.le)
    ).integral_pos_of_hasCompactSupport_nonneg_nonzero (hc.abs.rpow_const hp.ne')
      (fun y => Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_pos_of_pos (abs_pos.mpr hx) p).ne'

private lemma orbit_energy (L : Plane ≃ₗᵢ[ℝ] Plane) {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (p : ℝ) : (∫ x, ‖fderiv ℝ (f ∘ L) x‖ ^ p) = ∫ x, ‖fderiv ℝ f x‖ ^ p := by
  have heq (x : Plane) : ‖fderiv ℝ (f ∘ L) x‖ = ‖fderiv ℝ f (L x)‖ := by
    rw [fderiv_comp x (hf.differentiable (by simp) _) L.hasFDerivAt.differentiableAt,
      L.hasFDerivAt.fderiv, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
  simp_rw [heq]
  exact L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding (fun x => ‖fderiv ℝ f x‖ ^ p)

set_option maxHeartbeats 650000 in
theorem exists_nonnegative_invariant_trial {G : Type*} [Group G] [Fintype G]
    (L : G →* (Plane ≃ₗᵢ[ℝ] Plane)) {K : Set Plane} (hk : IsCompact K)
    (hi : (interior K).Nonempty) (hinv : ∀ g, (L g) ⁻¹' K = K)
    {p a : ℝ} (hp : 1 < p) (ha : firstEigenvalue K p < a) :
    ∃ u : Plane → ℝ, u ≠ 0 ∧ ContDiff ℝ ∞ u ∧ tsupport u ⊆ interior K ∧
      (∀ x, 0 ≤ u x) ∧ (∀ g x, u (L g x) = u x) ∧
      (∫ x, ‖fderiv ℝ u x‖ ^ p) / (∫ x, |u x| ^ p) < a := by
  classical
  have hp0 : 0 < p := by linarith
  let V : Set ℝ := {w | ∃ f : Plane → ℝ, f ≠ 0 ∧ ContDiff ℝ ∞ f ∧ tsupport f ⊆ interior K ∧
    w = (∫ x, ‖fderiv ℝ f x‖ ^ p) / ∫ x, |f x| ^ p}
  have hV : V.Nonempty := by
    obtain ⟨x,hx⟩ := hi
    obtain ⟨f, hsub, _, hf, _, hfx⟩ := exists_contDiff_tsupport_subset (n := ⊤)
      (isOpen_interior.mem_nhds hx)
    refine ⟨_,f,?_,hf,hsub,rfl⟩
    rintro rfl; simp at hfx
  obtain ⟨_, ⟨f, hne, hf, hs, rfl⟩, hfq⟩ := exists_lt_of_csInf_lt hV (show sInf V < a from ha)
  have hc : HasCompactSupport f := hk.of_isClosed_subset (isClosed_tsupport _) (hs.trans interior_subset)
  let m := ∫ x, |f x| ^ p
  let e := ∫ x, ‖fderiv ℝ f x‖ ^ p
  have hm : 0 < m := test_mass_pos hf hc hne hp0
  change e / m < a at hfq
  let fs (g : G) : Plane → ℝ := f ∘ (L g)
  have hcs (g : G) : HasCompactSupport (fs g) := hc.comp_homeomorph (L g).toHomeomorph
  have hfs (g : G) : ContDiff ℝ ∞ (fs g) := hf.comp (L g).contDiff
  let u (ε : ℝ) (x : Plane) := powerMean p ε (fun g => fs g x)
  have hsumMass : (∑ g : G, ∫ x, |fs g x| ^ p) = Fintype.card G * m := by
    have h (g : G) : (∫ x, |fs g x| ^ p) = m :=
      (L g).measurePreserving.integral_comp (L g).toHomeomorph.measurableEmbedding (fun x => |f x| ^ p)
    simp [h]
  have hsumEnergy : (∑ g : G, ∫ x, ‖fderiv ℝ (fs g) x‖ ^ p) = Fintype.card G * e := by
    have h (g : G) : (∫ x, ‖fderiv ℝ (fs g) x‖ ^ p) = e := orbit_energy (L g) hf p
    simp [h]
  let mass (ε : ℝ) := ∫ x, |u ε x| ^ p
  have hlim : Tendsto mass (𝓝 0) (𝓝 (Fintype.card G * m)) :=
    hsumMass ▸ tendsto_powerMean_mass (fun g => (hfs g).continuous) hcs hp0
  have hpos : 0 < (Fintype.card G : ℝ) * m := mul_pos (by exact_mod_cast Fintype.card_pos) hm
  have hrat : (Fintype.card G * e) / (Fintype.card G * m) < a := by
    rwa [mul_div_mul_left _ _ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card G : ℝ) ≠ 0)]
  have hevent := ((tendsto_const_nhds (x := (Fintype.card G : ℝ) * e)).div hlim hpos.ne').eventually_lt_const hrat
  obtain ⟨ε, hε, hmass, hratio⟩ : ∃ ε : ℝ, 0 < ε ∧ 0 < mass ε ∧
      Fintype.card G * e / mass ε < a := by
    apply Filter.Eventually.exists (f := 𝓝[>] (0:ℝ))
    filter_upwards [self_mem_nhdsWithin, (hlim.eventually_const_lt hpos).filter_mono nhdsWithin_le_nhds,
      hevent.filter_mono nhdsWithin_le_nhds] with ε h1 h2 h3 using ⟨h1,h2,h3⟩
  have henergy : (∫ x, ‖fderiv ℝ (u ε) x‖ ^ p) ≤ Fintype.card G * e :=
    hsumEnergy ▸ powerMean_energy_le hfs hcs hp hε
  refine ⟨u ε, ?_, contDiff_powerMean p hε hfs, ?_, fun _ => powerMean_nonneg hp0.le _ _, ?_, ?_⟩
  · intro hz
    have hz' : mass ε = 0 := by simp [mass, hz, Real.zero_rpow hp0.ne']
    linarith
  · apply (tsupport_powerMean_subset fs p ε).trans
    apply iUnion_subset
    intro g
    calc
      tsupport (fs g) = (L g).toHomeomorph ⁻¹' tsupport f := tsupport_comp_eq_preimage f (L g).toHomeomorph
      _ ⊆ (L g).toHomeomorph ⁻¹' interior K := preimage_mono hs
      _ = interior K := ((L g).toHomeomorph.preimage_interior K).trans (congrArg interior (hinv g))
  · intro g x
    have h (j : G) : fs j ((L g) x) = fs (j * g) x := by
      change f ((L j) ((L g) x)) = f ((L (j*g)) x)
      rw [map_mul]; rfl
    exact (congrArg (powerMean p ε) (funext h)).trans (powerMean_perm p ε (fun j => fs j x) (Equiv.mulRight g))
  · exact (div_le_div_of_nonneg_right henergy hmass.le).trans_lt hratio

theorem exists_invariant_trial {G : Type*} [Group G] [Fintype G]
    (L : G →* (Plane ≃ₗᵢ[ℝ] Plane)) {K : Set Plane} (hk : IsCompact K)
    (hi : (interior K).Nonempty) (hinv : ∀ g, (L g) ⁻¹' K = K)
    {p a : ℝ} (hp : 1 < p) (ha : firstEigenvalue K p < a) :
    ∃ u : Plane → ℝ, u ≠ 0 ∧ ContDiff ℝ ∞ u ∧ tsupport u ⊆ interior K ∧
      (∀ g x, u (L g x) = u x) ∧
      (∫ x, ‖fderiv ℝ u x‖ ^ p) / (∫ x, |u x| ^ p) < a := by
  obtain ⟨u,hn,hu,hs,_,hL,hq⟩ := exists_nonnegative_invariant_trial L hk hi hinv hp ha
  exact ⟨u,hn,hu,hs,hL,hq⟩

end BlaschkeLebesgue.SymmetricTrials

end

section

open Set Metric MeasureTheory

open scoped ContDiff

open OMA.S_arxiv_2011_07244

namespace BlaschkeLebesgue.Caps

lemma isClosed_capBody (c : Plane) (r : ℝ) (a : Fin 3 → Plane) : IsClosed (capBody c r a) := by
  apply isClosed_iUnion_of_finite
  intro i
  have eq : {x : Plane | ∀ z : Plane, closedBall c r ⊆ closedBall z 1 →
      a i ∈ closedBall z 1 → x ∈ closedBall z 1} =
      ⋂ z ∈ {z : Plane | closedBall c r ⊆ closedBall z 1 ∧ a i ∈ closedBall z 1},
        closedBall z 1 := by ext x; simp
  rw [eq]
  exact isClosed_biInter (fun _ _ => isClosed_closedBall)

lemma compact_capBody {c : Plane} {r : ℝ} {a : Fin 3 → Plane} (hr : r ≤ 1)
    (ha : ∀ i, a i ∈ closedBall c 1) : IsCompact (capBody c r a) := by
  apply (isCompact_closedBall c 1).of_isClosed_subset (isClosed_capBody c r a)
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact hi c (closedBall_subset_closedBall hr) (ha i)

lemma interior_capBody_nonempty (c : Plane) {r : ℝ} (hr : 0 < r) (a : Fin 3 → Plane) :
    (interior (capBody c r a)).Nonempty := by
  have hb := (isOpen_ball.subset_interior_iff).mpr
    (ball_subset_closedBall.trans (disk_subset_capBody c r a))
  exact ⟨c, hb (mem_ball_self hr)⟩

lemma capBody_map {L : Plane ≃ₗᵢ[ℝ] Plane} {a : Fin 3 → Plane} {σ : Equiv.Perm (Fin 3)}
    (hσ : ∀ i, L (a i) = a (σ i)) {r : ℝ} {x : Plane} (hx : x ∈ capBody 0 r a) :
    L x ∈ capBody 0 r a := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  apply mem_iUnion.mpr
  refine ⟨σ i, ?_⟩
  intro z hz ha
  have hdist (y : Plane) : dist y (L.symm z) = dist (L y) z := by
    rw [← L.dist_map y (L.symm z), L.apply_symm_apply]
  have hx' := hi (L.symm z) (fun y hy => by
    change dist y (L.symm z) ≤ 1
    rw [hdist]
    apply hz
    change dist (L y) 0 ≤ r
    simpa using hy) (by
    change dist (a i) (L.symm z) ≤ 1
    rwa [hdist, hσ])
  change dist (L x) z ≤ 1
  rwa [← hdist x]

lemma capBody_preimage {L : Plane ≃ₗᵢ[ℝ] Plane} {a : Fin 3 → Plane} {σ : Equiv.Perm (Fin 3)}
    (hσ : ∀ i, L (a i) = a (σ i)) (r : ℝ) : L ⁻¹' capBody 0 r a = capBody 0 r a := by
  ext x
  constructor
  · intro hx
    have hs (i) : L.symm (a i) = a (σ.symm i) :=
      L.symm_apply_eq.mpr (by rw [hσ, σ.apply_symm_apply])
    simpa using capBody_map hs (x := L x) hx
  · exact capBody_map hσ

theorem exists_cap_invariant_trial {G : Type*} [Group G] [Fintype G]
    (L : G →* (Plane ≃ₗᵢ[ℝ] Plane)) {u : Fin 3 → Plane} (hu : ∀ i, ‖u i‖ = 1)
    (hL : ∀ g, ∃ σ : Equiv.Perm (Fin 3), ∀ i, L g (u i) = u (σ i))
    {r p a : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hp : 1 < p)
    (ha : firstEigenvalue (capBody 0 r (fun i => (1-r) • u i)) p < a) :
    ∃ v : Plane → ℝ, v ≠ 0 ∧ ContDiff ℝ ∞ v ∧ tsupport v ⊆ interior (capBody 0 r (fun i => (1-r) • u i)) ∧
      (∀ g x, v (L g x) = v x) ∧ (∫ x, ‖fderiv ℝ v x‖ ^ p) / (∫ x, |v x| ^ p) < a := by
  apply SymmetricTrials.exists_invariant_trial L (compact_capBody hr1 ?_)
    (interior_capBody_nonempty 0 hr _) _ hp ha
  · intro i
    simpa [mem_closedBall, dist_zero_right, norm_smul, hu, Real.norm_of_nonneg (sub_nonneg.mpr hr1)]
      using (show 1-r ≤ 1 by linarith)
  · intro g
    obtain ⟨σ, hs⟩ := hL g
    exact capBody_preimage (σ := σ) (fun i => by simp [map_smul, hs]) r

open scoped RealInnerProductSpace

lemma span_equilateral_frame {u : Fin 3 → Plane} (hu : ∀ i, ‖u i‖ = 1)
    (hd : dist (u 0) (u 1) = Real.sqrt 3) : Submodule.span ℝ (range u) = ⊤ := by
  have hg : ⟪u 0, u 1⟫ = -(1/2 : ℝ) := by
    have he := norm_sub_sq_real (u 0) (u 1)
    rw [← dist_eq_norm, hd, Real.sq_sqrt (by norm_num), hu 0, hu 1] at he
    linarith
  let b : Fin 2 → Plane := ![u 0, u 1]
  have hli : LinearIndependent ℝ b := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro f hf i
    have hz : f 0 • u 0 + f 1 • u 1 = 0 := by simpa [b, Fin.sum_univ_two] using hf
    have h0 := congrArg (fun y => ⟪y, u 0⟫) hz
    have h1 := congrArg (fun y => ⟪y, u 1⟫) hz
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu,
      one_pow, inner_zero_left, real_inner_comm (u 0) (u 1), hg] at h0 h1
    fin_cases i
    · change f 0 = 0
      linarith
    · change f 1 = 0
      linarith
  have hspan := hli.span_eq_top_of_card_eq_finrank (by simp [Plane])
  have hb : range b ⊆ range u := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  exact top_unique (hspan ▸ Submodule.span_mono (R := ℝ) hb)

abbrev FrameIsometry := Plane ≃ₗᵢ[ℝ] Plane

def frameGroup (u : Fin 3 → Plane) : Subgroup (FrameIsometry × Equiv.Perm (Fin 3)) where
  carrier := {z | ∀ i, z.1 (u i) = u (z.2 i)}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro x y hx hy i
    change x.1 (y.1 (u i)) = u (x.2 (y.2 i))
    rw [hy i, hx]
  inv_mem' := by
    intro x hx i
    apply x.1.injective
    change x.1 (x.1.symm (u i)) = x.1 (u (x.2.symm i))
    rw [x.1.apply_symm_apply, hx, x.2.apply_symm_apply]

lemma finite_frameGroup {u : Fin 3 → Plane} (hspan : Submodule.span ℝ (range u) = ⊤) :
    Finite (frameGroup u) := by
  apply Finite.of_injective (fun g : frameGroup u => g.val.2)
  intro g h he
  change g.val.2 = h.val.2 at he
  apply Subtype.ext
  apply Prod.ext _ he
  have e : g.val.1.toLinearEquiv.toLinearMap = h.val.1.toLinearEquiv.toLinearMap := by
    apply LinearMap.ext_on_range hspan
    intro i
    change g.val.1 (u i) = h.val.1 (u i)
    rw [g.property i, h.property i, he]
  exact DFunLike.ext _ _ (fun x => LinearMap.congr_fun e x)

theorem exists_equilateral_cap_invariant_trial {u : Fin 3 → Plane} (hu : ∀ i, ‖u i‖ = 1)
    (hd : dist (u 0) (u 1) = Real.sqrt 3) {r p a : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hp : 1 < p)
    (ha : firstEigenvalue (capBody 0 r (fun i => (1-r) • u i)) p < a) :
    ∃ v : Plane → ℝ, v ≠ 0 ∧ ContDiff ℝ ∞ v ∧ tsupport v ⊆ interior (capBody 0 r (fun i => (1-r) • u i)) ∧
      (∀ (L : FrameIsometry) (σ : Equiv.Perm (Fin 3)), (∀ i, L (u i) = u (σ i)) →
        ∀ x, v (L x) = v x) ∧ (∫ x, ‖fderiv ℝ v x‖ ^ p) / (∫ x, |v x| ^ p) < a := by
  classical
  let := finite_frameGroup (span_equilateral_frame hu hd)
  let := Fintype.ofFinite (frameGroup u)
  let ρ : frameGroup u →* FrameIsometry :=
    (MonoidHom.fst _ _).comp (frameGroup u).subtype
  obtain ⟨v, hne, hs, ht, hi, hv⟩ := exists_cap_invariant_trial ρ hu
    (fun g => ⟨g.val.2, g.property⟩) hr hr1 hp ha
  exact ⟨v, hne, hs, ht, fun L σ hL => hi ⟨(L, σ), hL⟩, hv⟩

end BlaschkeLebesgue.Caps

end

section

open Set Metric Filter

open scoped Topology

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.SectorTransplant

namespace BlaschkeLebesgue.Caps

theorem interior_of_piecewise_inclusion {ι : Type*} [Finite ι] (D : Dissection ι)
    {source target : Set Plane}
    (hseam : ∀ i j x, x ∈ closure (D.piece i) → x ∈ closure (D.piece j) →
      D.move i x ∈ interior source → D.move j x ∈ interior source)
    (hsubset : ∀ i x, x ∈ closure (D.piece i) → D.move i x ∈ source → x ∈ target)
    (i : ι) (x : Plane) (hi : x ∈ closure (D.piece i))
    (hx : D.move i x ∈ interior source) : x ∈ interior target := by
  apply mem_interior_iff_mem_nhds.mpr
  have hlocal (j : ι) : ∀ᶠ y in 𝓝 x, y ∈ closure (D.piece j) → y ∈ target := by
    by_cases hj : x ∈ closure (D.piece j)
    · have hjx := hseam i j x hi hj hx
      have openPre : IsOpen (D.move j ⁻¹' interior source) := isOpen_interior.preimage (D.move j).continuous
      filter_upwards [openPre.mem_nhds hjx] with y hy hyn
      exact hsubset j y hyn (interior_subset hy)
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hj] with y hy hyn
      exact False.elim (hy hyn)
  filter_upwards [eventually_all.mpr hlocal] with y hy
  obtain ⟨j, hj⟩ := mem_iUnion.mp (D.closuresCover ▸ mem_univ y)
  exact hy j hj

theorem radialCaps_interior_map {r : ℝ} {v : Fin 3 → Plane} {L : FrameIsometry}
    {σ : Equiv.Perm (Fin 3)} (hs : ∀ i, L (v i) = v (σ i)) {x : Plane}
    (h : x ∈ interior (radialCaps r v)) : L x ∈ interior (radialCaps r v) := by
  have pre : L.toHomeomorph ⁻¹' radialCaps r v = radialCaps r v :=
    capBody_preimage (σ := σ) (fun i => by simp [map_smul, hs]) r
  change x ∈ L.toHomeomorph ⁻¹' interior (radialCaps r v)
  rwa [L.toHomeomorph.preimage_interior, pre]

theorem capDissection_interior_of_subset {ι : Type*} [Finite ι] (D : Dissection ι)
    {r : ℝ} {u v : Fin 3 → Plane}
    (hseam : ∀ i j x, x ∈ closure (D.piece i) → x ∈ closure (D.piece j) →
      ∃ (L : FrameIsometry) (σ : Equiv.Perm (Fin 3)),
        (∀ k, L (v k) = v (σ k)) ∧ L (D.move i x) = D.move j x)
    (hsubset : ∀ i x, x ∈ closure (D.piece i) → D.move i x ∈ radialCaps r v →
      x ∈ radialCaps r u) (i : ι) (x : Plane) (hi : x ∈ closure (D.piece i))
    (hx : D.move i x ∈ interior (radialCaps r v)) : x ∈ interior (radialCaps r u) := by
  apply interior_of_piecewise_inclusion D _ hsubset i x hi hx
  intro j k y hj hk hy
  obtain ⟨L, σ, hσ, he⟩ := hseam j k y hj hk
  rw [← he]
  exact radialCaps_interior_map hσ hy

end BlaschkeLebesgue.Caps

end

section

open Set Function MeasureTheory ContinuousLinearMap Metric Filter

open scoped ContDiff Convolution Topology Pointwise NNReal

open OMA.S_arxiv_2011_07244

namespace BlaschkeLebesgue.TrialMollification

noncomputable def smooth (φ : ContDiffBump (0 : Plane)) (u : Plane → ℝ) : Plane → ℝ :=
  φ.normed volume ⋆[lsmul ℝ ℝ, volume] u

lemma contDiff_smooth (φ : ContDiffBump (0 : Plane)) {u : Plane → ℝ} (hu : Continuous u) :
    ContDiff ℝ ∞ (smooth φ u) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hu.locallyIntegrable

theorem tsupport_smooth_subset (φ : ContDiffBump (0 : Plane)) (u : Plane → ℝ) :
    tsupport (smooth φ u) ⊆ cthickening φ.rOut (tsupport u) := by
  apply closure_minimal _ isClosed_cthickening
  intro x hx
  obtain ⟨t, ht, y, hy, hsum⟩ := support_convolution_subset (L := lsmul ℝ ℝ) hx
  rw [φ.support_normed_eq] at ht
  apply mem_cthickening_of_dist_le x y _ _ (subset_closure hy)
  have hnorm : ‖t‖ < φ.rOut := by simpa [mem_ball] using ht
  simpa [← hsum, dist_eq_norm] using hnorm.le

theorem lipschitz_smooth (φ : ContDiffBump (0 : Plane)) {u : Plane → ℝ} {C : ℝ≥0}
    (h : LipschitzWith C u) : LipschitzWith C (smooth φ u) := by
  have hint : ConvolutionExists (φ.normed volume) u (lsmul ℝ ℝ) volume :=
    φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
      (lsmul ℝ ℝ) φ.integrable_normed.locallyIntegrable h.continuous
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [Real.dist_eq, smooth, convolution_def, convolution_def, ← integral_sub (hint x) (hint y)]
  calc
    _ ≤ ∫ t, |((lsmul ℝ ℝ) (φ.normed volume t)) (u (x-t)) -
        ((lsmul ℝ ℝ) (φ.normed volume t)) (u (y-t))| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := volume) (fun t => (lsmul ℝ ℝ (φ.normed volume t)) (u (x-t)) -
          (lsmul ℝ ℝ (φ.normed volume t)) (u (y-t)))
    _ ≤ ∫ t, φ.normed volume t * (C * dist x y) := by
      apply integral_mono ((hint x).sub (hint y)).norm (φ.integrable_normed.mul_const _)
      intro t
      change |φ.normed volume t * u (x-t) - φ.normed volume t * u (y-t)| ≤ _
      rw [← mul_sub, abs_mul, abs_of_nonneg (φ.nonneg_normed t)]
      apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed t)
      simpa [Real.dist_eq] using h.dist_le_mul (x-t) (y-t)
    _ = _ := by rw [integral_mul_const, φ.integral_normed, one_mul]

lemma smooth_eventuallyEq {φ : ContDiffBump (0 : Plane)} {f g : Plane → ℝ} {x : Plane}
    {r : ℝ} (he : EqOn f g (ball x r)) (hr : φ.rOut < r) :
    smooth φ f =ᶠ[𝓝 x] smooth φ g := by
  filter_upwards [ball_mem_nhds x (sub_pos.mpr hr)] with y hy
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ support (φ.normed volume)
  · rw [φ.support_normed_eq] at ht
    have hb : y-t ∈ ball x r := by
      apply (dist_triangle (y-t) y x).trans_lt
      have hd : dist (y - t) y = dist t 0 := by simp [dist_eq_norm]
      rw [hd]
      exact (add_lt_add ht hy).trans_eq (by ring)
    rw [he hb]
  · simp [notMem_support.mp ht]

theorem tendsto_fderiv_smooth {φ : ℕ → ContDiffBump (0 : Plane)}
    (hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0)) {f g : Plane → ℝ} {x : Plane}
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (he : f =ᶠ[𝓝 x] g) :
    Tendsto (fun n => fderiv ℝ (smooth (φ n) f) x) atTop (𝓝 (fderiv ℝ f x)) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp he
  rw [he.fderiv_eq]
  apply Tendsto.congr' _ (ContDiffBump.convolution_tendsto_right_of_continuous
      (μ := volume) hφ (hg.continuous_fderiv one_ne_zero) x)
  filter_upwards [hφ.eventually_lt_const hr] with n hn
  rw [(smooth_eventuallyEq hball hn).fderiv_eq]
  have hd := (hc.hasFDerivAt_convolution_right (μ := volume) (lsmul ℝ ℝ)
    (φ n).integrable_normed.locallyIntegrable hg x).fderiv
  exact hd.symm

private noncomputable def kernel (n : ℕ) : ContDiffBump (0 : Plane) where
  rIn := (1 / ((n : ℝ) + 1)) / 2
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

private lemma kernel_tendsto : Tendsto (fun n => (kernel n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma kernel_le_one (n : ℕ) : (kernel n).rOut ≤ 1 := by
  change 1 / ((n : ℝ) + 1) ≤ 1
  apply (div_le_iff₀ (by positivity)).mpr
  simp

private lemma compact_tendsto_integral_pow {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → Plane → E} {g : Plane → E} {k : Set Plane} (hk : IsCompact k)
    (hf : ∀ n, Continuous (f n)) (ht : ∀ n, tsupport (f n) ⊆ k)
    {M p : ℝ} (hp : 0 < p) (hbound : ∀ n x, ‖f n x‖ ≤ M)
    (hlim : ∀ᵐ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, ‖f n x‖ ^ p) atTop (𝓝 (∫ x, ‖g x‖ ^ p)) := by
  classical
  apply tendsto_integral_of_dominated_convergence (k.indicator (fun _ => M ^ p))
  · exact fun n => ((hf n).norm.rpow_const fun _ => Or.inr hp.le).aestronglyMeasurable
  · exact (integrable_indicator_iff hk.measurableSet).mpr (integrableOn_const hk.measure_lt_top.ne)
  · intro n
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    by_cases hx : x ∈ k
    · rw [indicator_of_mem hx]
      exact Real.rpow_le_rpow (norm_nonneg _) (hbound n x) hp.le
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (fun h => hx (ht n h)),
        norm_zero, Real.zero_rpow hp.ne']
  · filter_upwards [hlim] with x hx
    exact hx.norm.rpow_const (Or.inr hp.le)

theorem eigenvalue_le_piecewise_quotient {K : Set Plane} {u : Plane → ℝ} {C : ℝ≥0}
    (hlip : LipschitzWith C u) (hc : HasCompactSupport u) (hs : tsupport u ⊆ interior K)
    (hne : u ≠ 0) (hpiece : ∀ᵐ x, ∃ g : Plane → ℝ, ContDiff ℝ 1 g ∧
      HasCompactSupport g ∧ u =ᶠ[𝓝 x] g) {p : ℝ} (hp : 0 < p) :
    firstEigenvalue K p ≤ (∫ x, ‖fderiv ℝ u x‖ ^ p) / (∫ x, |u x| ^ p) := by
  let w := fun n => smooth (kernel n) u
  let k := cthickening 1 (tsupport u)
  have hk : IsCompact k := hc.isCompact.cthickening
  have hts (n) : tsupport (w n) ⊆ k :=
    (tsupport_smooth_subset _ _).trans (cthickening_mono (kernel_le_one n) _)
  have hsm (n) : ContDiff ℝ ∞ (w n) := contDiff_smooth _ hlip.continuous
  have henergy : Tendsto (fun n => ∫ x, ‖fderiv ℝ (w n) x‖ ^ p) atTop
      (𝓝 (∫ x, ‖fderiv ℝ u x‖ ^ p)) := by
    apply compact_tendsto_integral_pow hk (fun n => (hsm n).continuous_fderiv (by simp))
      (fun n => (tsupport_fderiv_subset ℝ).trans (hts n)) hp
      (fun n x => norm_fderiv_le_of_lipschitz ℝ (lipschitz_smooth (kernel n) hlip))
    filter_upwards [hpiece] with x hx
    obtain ⟨g, hg, hgk, he⟩ := hx
    exact tendsto_fderiv_smooth kernel_tendsto hg hgk he
  have hmass : Tendsto (fun n => ∫ x, |w n x| ^ p) atTop (𝓝 (∫ x, |u x| ^ p)) := by
    obtain ⟨M, hM⟩ := hc.isCompact.exists_bound_of_continuousOn hlip.continuous.continuousOn
    have hb (x) : ‖u x‖ ≤ max M 0 := by
      by_cases hx : x ∈ tsupport u
      · exact (hM x hx).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
        exact le_max_right _ _
    apply compact_tendsto_integral_pow hk (fun n => (hsm n).continuous) hts hp
      (M := max M 0)
    · intro n x
      simpa [w, smooth] using dist_convolution_le (le_max_right M 0)
        ((kernel n).support_normed_eq (μ := volume)).subset (kernel n).nonneg_normed
        (kernel n).integral_normed hlip.continuous.aestronglyMeasurable
        (x₀ := x) (z₀ := 0) (fun y _ => by simpa using hb y)
    · exact Eventually.of_forall
        (ContDiffBump.convolution_tendsto_right_of_continuous kernel_tendsto hlip.continuous)
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  change u x ≠ 0 at hx
  have hpos : 0 < ∫ y, |u y| ^ p :=
    (hlip.continuous.abs.rpow_const (fun _ => Or.inr hp.le)
      ).integral_pos_of_hasCompactSupport_nonneg_nonzero (hc.abs.rpow_const hp.ne')
        (fun y => Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_pos_of_pos (abs_pos.mpr hx) p).ne'
  obtain ⟨δ, hδ, hδs⟩ := hc.isCompact.exists_cthickening_subset_open isOpen_interior hs
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (henergy.div hmass hpos.ne') ?_
  filter_upwards [kernel_tendsto.eventually_lt_const hδ, hmass.eventually_const_lt hpos] with n hn hpositive
  unfold firstEigenvalue
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨v, _, _, _, rfl⟩
    exact div_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  · refine ⟨w n, ?_, hsm n, (tsupport_smooth_subset _ _).trans ((cthickening_mono hn.le _).trans hδs), rfl⟩
    intro he
    simp [he, Real.zero_rpow hp.ne'] at hpositive

end BlaschkeLebesgue.TrialMollification

end

section

open Set Metric MeasureTheory Filter Function

open scoped Topology ContDiff

open OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.SectorTransplant BlaschkeLebesgue.TrialMollification

namespace BlaschkeLebesgue.Caps

structure CapDissection (r : ℝ) (u v : Fin 3 → Plane) (n : ℕ) extends Dissection (Fin n) where
  seam : ∀ i j x, x ∈ closure (piece i) → x ∈ closure (piece j) →
    ∃ (L : FrameIsometry) (σ : Equiv.Perm (Fin 3)),
      (∀ k, L (v k) = v (σ k)) ∧ L (move i x) = move j x
  subset : ∀ i x, x ∈ closure (piece i) → move i x ∈ radialCaps r v →
    x ∈ radialCaps r u

theorem eigenvalue_le_of_capDissection {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {u v : Fin 3 → Plane} (hv : IsEquilateralFrame v) {n : ℕ} (D : CapDissection r u v n)
    {p : ℝ} (hp : 1 < p) :
    firstEigenvalue (radialCaps r u) p ≤ firstEigenvalue (radialCaps r v) p := by
  by_contra! hlt
  obtain ⟨f, hne, hf, hs, hinv, hq⟩ := exists_equilateral_cap_invariant_trial hv.1
    (hv.2 0 1 (by decide)) hr hr1 hp hlt
  have hc : HasCompactSupport f :=
    (compact_capBody hr1 (fun i => by
      rw [mem_closedBall, dist_eq_norm, sub_zero, norm_smul_of_nonneg (sub_nonneg.mpr hr1), hv.1 i]
      linarith)).of_isClosed_subset (isClosed_tsupport f) (hs.trans interior_subset)
  have agree i j x (hi : x ∈ closure (D.piece i)) (hj : x ∈ closure (D.piece j)) :
      f (D.move i x) = f (D.move j x) := by
    obtain ⟨L, σ, hσ, hL⟩ := D.seam _ _ _ hi hj
    simpa only [hL] using (hinv L σ hσ (D.move i x)).symm
  have hp' : 0 < p := by linarith
  obtain ⟨w, ⟨C, hlip⟩, hsupp, hwg, hmass, henergy⟩ :=
    transplant D.toDissection hf hc hp' agree
  have hwc : HasCompactSupport w := by
    apply (isCompact_iUnion (fun i : Fin n => (D.move i).toHomeomorph.isCompact_preimage.mpr hc)
      ).of_isClosed_subset (isClosed_tsupport w)
    exact hsupp.trans (iUnion_mono fun _ => inter_subset_right)
  have hinside : tsupport w ⊆ interior (radialCaps r u) := by
    intro x hx
    obtain ⟨i, hi, hy⟩ := mem_iUnion.mp (hsupp hx)
    exact capDissection_interior_of_subset D.toDissection D.seam D.subset _ x hi (hs hy)
  have hwn : w ≠ 0 := by
    intro hz
    have hpos := smoothRayleigh_den_pos hf hc hne hp'
    simp [hz, Real.zero_rpow hp'.ne'] at hmass
    linarith
  have hloc : ∀ᵐ x, ∃ g : Plane → ℝ, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ w =ᶠ[𝓝 x] g := by
    filter_upwards [D.coverAE] with x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    refine ⟨f ∘ D.move i, (hf.comp (D.move i).toAffineIsometry.toContinuousAffineMap.contDiff
      ).of_le (by simp), hc.comp_homeomorph (D.move i).toHomeomorph, ?_⟩
    exact Filter.mem_of_superset ((D.isOpen i).mem_nhds hi) fun y hy => hwg i (subset_closure hy)
  have hb := eigenvalue_le_piecewise_quotient hlip hwc hinside hwn hloc hp'
  rw [hmass, henergy] at hb
  exact (not_lt_of_ge hb) hq

def HasAngularDissections : Prop :=
  ∀ r : ℝ, 1 - 1 / Real.sqrt 3 < r → r < 1 / 2 →
  ∀ u : Fin 3 → Plane, (∀ i, ‖u i‖ = 1) → 0 ∈ convexHull ℝ (range u) →
    (∀ i j, (1-r) * dist (u i) (u j) ≤ 1) →
    ∃ v, IsEquilateralFrame v ∧ ∃ n, Nonempty (CapDissection r u v n)

theorem H1_of_capDissections (hg : HasAngularDissections) : H1 := by
  apply H1_of_angular_balancing
  intro r hlo hhi u hu h0 hd p hp
  obtain ⟨v, hv, n, ⟨D⟩⟩ := hg r hlo hhi u hu h0 hd
  exact ⟨v, hv, eigenvalue_le_of_capDissection (minRadius_pos.trans hlo) (by linarith) hv D hp⟩

end BlaschkeLebesgue.Caps

end

section

open Set Metric OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.Caps

namespace BlaschkeLebesgue.H2Endpoints

theorem disk_sector {a b c z x : Plane} {l n : ℝ}
    (ha : dist a c = 1) (hb : dist b c = 1)
    (haz : a ∈ closedBall z 1) (hbz : b ∈ closedBall z 1)
    (hx : x ∈ closedBall c 1) (hl : 0 ≤ l) (hn : 0 ≤ n) (hs : 1 ≤ l+n)
    (hcomb : x-c = l • (a-c) + n • (b-c)) : x ∈ closedBall z 1 := by
  have endpt {y : Plane} (hy : dist y c = 1) (hyz : y ∈ closedBall z 1) :
      ‖z-c‖^2 ≤ 2 * inner ℝ (y-c) (z-c) := by
    rw [dist_eq_norm] at hy
    have h : ‖(y-c)-(z-c)‖ ≤ 1 := by simpa [dist_eq_norm, sub_sub_sub_cancel_right] using mem_closedBall.mp hyz
    have he := norm_sub_square (y-c) (z-c)
    rw [hy] at he
    nlinarith only [he, sq_le_sq' (by linarith [norm_nonneg ((y-c)-(z-c))]) h]
  have hp := mul_le_mul_of_nonneg_left (endpt ha haz) hl
  have hq := mul_le_mul_of_nonneg_left (endpt hb hbz) hn
  have hh := mul_le_mul_of_nonneg_right hs (sq_nonneg ‖z-c‖)
  have he := norm_sub_square (x-c) (z-c)
  rw [sub_sub_sub_cancel_right] at he
  have hdir : inner ℝ (x-c) (z-c) = l * inner ℝ (a-c) (z-c) + n * inner ℝ (b-c) (z-c) := by
    rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rw [hdir] at he
  have hx' : ‖x-c‖ ≤ 1 := by simpa [dist_eq_norm] using mem_closedBall.mp hx
  change dist x z ≤ 1
  rw [dist_eq_norm]
  nlinarith only [hp,hq,hh,he,sq_le_sq' (by linarith [norm_nonneg (x-c)]) hx', sq_nonneg (‖x-z‖-1)]

theorem minor_arc_mem_disk {a b c z x : Plane} {l n : ℝ}
    (ha : dist a c = 1) (hb : dist b c = 1) (hx : dist x c = 1)
    (haz : a ∈ closedBall z 1) (hbz : b ∈ closedBall z 1)
    (hl : 0 ≤ l) (hn : 0 ≤ n) (hcomb : x-c = l • (a-c) + n • (b-c)) :
    x ∈ closedBall z 1 := by
  apply disk_sector ha hb haz hbz (mem_closedBall.mpr hx.le) hl hn _ hcomb
  have h := norm_add_le (l • (a-c)) (n • (b-c))
  rw [← hcomb, ← dist_eq_norm, hx, norm_smul, norm_smul, ← dist_eq_norm, ← dist_eq_norm,
    ha, hb, Real.norm_eq_abs, abs_of_nonneg hl, Real.norm_eq_abs, abs_of_nonneg hn] at h
  linarith

private theorem triangle_mem_disk {a b x z : Plane} {l n : ℝ} (hl : 0 ≤ l) (hn : 0 ≤ n)
    (hs : l+n ≤ 1) (hx : x = l • a + n • b) (h0 : (0:Plane) ∈ closedBall z 1)
    (ha : a ∈ closedBall z 1) (hb : b ∈ closedBall z 1) : x ∈ closedBall z 1 := by
  have he : x-z = l • (a-z) + n • (b-z) + (1-l-n) • (0-z) := by rw [hx]; module
  have bound {y : Plane} {t : ℝ} (ht : 0 ≤ t) (hy : y ∈ closedBall z 1) : ‖t • (y-z)‖ ≤ t := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
    simpa using mul_le_mul_of_nonneg_left (show ‖y-z‖ ≤ 1 from (dist_eq_norm y z) ▸ mem_closedBall.mp hy) ht
  change dist x z ≤ 1
  rw [dist_eq_norm, he]
  linarith [norm_add_le (l • (a-z) + n • (b-z)) ((1-l-n) • (0-z)),
    norm_add_le (l • (a-z)) (n • (b-z)), bound hl ha, bound hn hb, bound (by linarith : 0 ≤ 1-l-n) h0]

theorem wedge_beyond_chord {a b c z x : Plane} {l n k : ℝ}
    (hl : 0 ≤ l) (hn : 0 ≤ n) (hk : 0 ≤ k) (hc : c = -k • b)
    (ha : dist a c = 1) (hb : dist b c = 1) (hx : x ∈ closedBall c 1)
    (haPos : 0 < inner ℝ a (a-c)) (hbPos : 0 ≤ inner ℝ b (a-c))
    (hcomb : x = l • a + n • b) (hs : 1 < l+n)
    (haz : a ∈ closedBall z 1) (hbz : b ∈ closedBall z 1) : x ∈ closedBall z 1 := by
  have hxc : ‖x-c‖ ≤ 1 := by simpa [dist_eq_norm] using mem_closedBall.mp hx
  have hac : ‖a-c‖ = 1 := by simpa [dist_eq_norm] using ha
  have hh := real_inner_le_norm (x-c) (a-c)
  rw [hac, mul_one] at hh
  have he : x-c = (l-1) • a + n • b + (a-c) := by rw [hcomb]; module
  replace hh := hh.trans hxc
  rw [he, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hac] at hh
  have hl1 : l ≤ 1 := by
    by_contra! h
    nlinarith only [hh, hxc, mul_pos (sub_pos.mpr h) haPos, mul_nonneg hn hbPos]
  let t := (n+k*(1-l))/(1+k)
  have hkt : 0 < 1+k := by linarith
  have ht : 0 ≤ t := div_nonneg (by positivity [sub_nonneg.mpr hl1]) hkt.le
  have hcoef : (1+k)*t = n+k*(1-l) := by dsimp [t]; field_simp
  apply disk_sector ha hb haz hbz hx hl ht
  · by_contra! h
    nlinarith only [hcoef, hs, mul_lt_mul_of_pos_left h hkt]
  · calc
      x-c = l • a + (n+k) • b := by rw [hcomb,hc]; module
      _ = l • a + (l*k+(1+k)*t) • b := by rw [show n+k=l*k+(1+k)*t by linarith only [hcoef]]
      _ = _ := by rw [hc]; module

theorem wedge_mem_disk {a b c z x : Plane} {l n k : ℝ}
    (hl : 0 ≤ l) (hn : 0 ≤ n) (hk : 0 ≤ k) (hc : c = -k • b)
    (ha : dist a c = 1) (hb : dist b c = 1) (hx : x ∈ closedBall c 1)
    (haPos : 0 < inner ℝ a (a-c)) (hbPos : 0 ≤ inner ℝ b (a-c))
    (hcomb : x = l • a + n • b) (h0z : (0:Plane) ∈ closedBall z 1)
    (haz : a ∈ closedBall z 1) (hbz : b ∈ closedBall z 1) : x ∈ closedBall z 1 := by
  by_cases hs : l+n ≤ 1
  · exact triangle_mem_disk hl hn hs hcomb h0z haz hbz
  · exact wedge_beyond_chord hl hn hk hc ha hb hx haPos hbPos hcomb (lt_of_not_ge hs) haz hbz

theorem frame_inner {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) {i j : Fin 3} (hij : i ≠ j) :
    inner ℝ (u i) (u j) = -(1/2) := by
  have h := norm_sub_square (u i) (u j)
  rw [← dist_eq_norm, hu.2 _ _ hij, Real.sq_sqrt (by norm_num), hu.1, hu.1] at h
  linarith

theorem frame_third {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) : u 2 = -(u 0) - u 1 := by
  have hd (i : Fin 3) : inner ℝ (u i) (u i) = 1 := by rw [real_inner_self_eq_norm_sq, hu.1]; norm_num
  have h : u 0 + u 1 + u 2 = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simp only [inner_add_left, inner_add_right, hd, frame_inner hu (show (0:Fin 3) ≠ 1 by decide),
      frame_inner hu (show (1:Fin 3) ≠ 0 by decide), frame_inner hu (show (0:Fin 3) ≠ 2 by decide),
      frame_inner hu (show (2:Fin 3) ≠ 0 by decide), frame_inner hu (show (1:Fin 3) ≠ 2 by decide),
      frame_inner hu (show (2:Fin 3) ≠ 1 by decide)]
    norm_num
  linear_combination (norm := abel) h

private theorem frame_basis {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) :
    LinearIndependent ℝ ![u 0, u 1] := by
  rw [linearIndependent_fin2]
  change u 1 ≠ 0 ∧ ∀ s : ℝ, s • u 1 ≠ u 0
  constructor
  · intro h
    simpa [h] using hu.1 1
  · intro s h
    have h10 := congrArg (fun x => inner ℝ x (u 1)) h
    have h00 := congrArg (fun x => inner ℝ x (u 0)) h
    change inner ℝ (s • u 1) (u 1) = inner ℝ (u 0) (u 1) at h10
    change inner ℝ (s • u 1) (u 0) = inner ℝ (u 0) (u 0) at h00
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu.1, frame_inner hu (by decide)] at h10
    rw [real_inner_smul_left, frame_inner hu (by decide), real_inner_self_eq_norm_sq, hu.1] at h00
    linarith

theorem frame_wedge_cover {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) (x : Plane) :
    ∃ (i j : Fin 3) (l n : ℝ), i ≠ j ∧ 0 ≤ l ∧ 0 ≤ n ∧ x = l • u i - n • u j := by
  have hsp := (frame_basis hu).span_eq_top_of_card_eq_finrank (by simp [finrank_euclideanSpace])
  rw [Matrix.range_cons_cons_empty] at hsp
  obtain ⟨s,t,h⟩ := Submodule.mem_span_pair.mp (show x ∈ Submodule.span ℝ {u 0,u 1} from hsp ▸ Submodule.mem_top)
  have h2 := frame_third hu
  rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht
  · rcases le_total t s with hc | hc
    · exact ⟨0,2,s-t,t,by decide,by linarith,ht,by rw [← h,h2]; module⟩
    · exact ⟨1,2,t-s,s,by decide,by linarith,hs,by rw [← h,h2]; module⟩
  · exact ⟨0,1,s,-t,by decide,hs,by linarith,by rw [← h]; module⟩
  · exact ⟨1,0,t,-s,by decide,ht,by linarith,by rw [← h]; module⟩
  · rcases le_total t s with hc | hc
    · exact ⟨2,1,-s,s-t,by decide,by linarith,by linarith,by rw [← h,h2]; module⟩
    · exact ⟨2,0,-t,t-s,by decide,by linarith,by linarith,by rw [← h,h2]; module⟩

theorem align_point (a b : Plane) : ∃ e : Plane ≃ᵃⁱ[ℝ] Plane,
    e a = b ∧ ∀ x, dist x a = dist x b → e x = x := by
  let f := (ℝ ∙ (b-a))ᗮ.reflection.toAffineIsometryEquiv
  let e := ((AffineIsometryEquiv.vaddConst (𝕜 := ℝ) a).symm.trans f).trans
    (AffineIsometryEquiv.vaddConst (𝕜 := ℝ) b)
  have he (x : Plane) : e x = (ℝ ∙ (b-a))ᗮ.reflection (x-a) + b := rfl
  refine ⟨e, by simp [he], fun x hx => ?_⟩
  have h := Submodule.reflection_sub (show ‖x-a‖ = ‖x-b‖ by simpa [dist_eq_norm] using hx)
  rw [sub_sub_sub_cancel_left] at h
  rw [he,h,sub_add_cancel]

theorem align_triangles {u v : Fin 3 → Plane}
    (h : ∀ i j, dist (u i) (u j) = dist (v i) (v j)) :
    ∃ e : Plane ≃ᵃⁱ[ℝ] Plane, ∀ i, e (u i) = v i := by
  obtain ⟨f,h0,_⟩ := align_point (u 0) (v 0)
  obtain ⟨g,h1,hg⟩ := align_point (f (u 1)) (v 1)
  have h0' : g (f (u 0)) = v 0 := (hg _ (by rw [f.dist_map,h 0 1,h0])).trans h0
  let w := f.trans g
  have hw0 : w (u 0) = v 0 := h0'
  have hw1 : w (u 1) = v 1 := h1
  obtain ⟨k,h2,hk⟩ := align_point (w (u 2)) (v 2)
  refine ⟨w.trans k, fun i => ?_⟩
  fin_cases i
  · exact (hk (w (u 0)) (by rw [w.dist_map,h 0 2,hw0])).trans hw0
  · exact (hk (w (u 1)) (by rw [w.dist_map,h 1 2,hw1])).trans hw1
  · exact h2

private theorem scaled_frame_dist {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) {i j : Fin 3} (hij : i ≠ j) :
    dist ((1/Real.sqrt 3) • u i) ((1/Real.sqrt 3) • u j) = 1 := by
  rw [dist_eq_norm, ← smul_sub, norm_smul_of_nonneg (by positivity), ← dist_eq_norm, hu.2 _ _ hij]
  field_simp

theorem radialCaps_at_minRadius {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) :
    radialCaps (1-1/Real.sqrt 3) u = reuleaux (fun i => (1/Real.sqrt 3) • u i) := by
  let R := 1/Real.sqrt 3
  let r := 1-R
  have hR : 0 < R := by dsimp [R]; positivity
  have hr : 0 < r := minRadius_pos
  have hrR : r+R = 1 := by dsimp [r]; ring
  have hRr : 1-r=R := by linarith
  let A := fun i => R • u i
  let B := fun i => (-r) • u i
  have hAn (i : Fin 3) : ‖A i‖ = R := by simp [A, norm_smul_of_nonneg hR.le, hu.1]
  have hBn (i : Fin 3) : ‖B i‖ = r := by simp [B, norm_smul, Real.norm_eq_abs,abs_of_nonneg hr.le, hu.1]
  have hA (i j : Fin 3) (hij : i ≠ j) : dist (A i) (A j) = 1 := scaled_frame_dist hu hij
  have hAB (j : Fin 3) : dist (B j) (A j) = 1 := by
    rw [dist_eq_norm,show B j - A j = -(u j) by dsimp [B,A]; rw [← sub_smul,show -r-R = -1 by linarith, neg_one_smul]]
    simp [hu.1]
  change capBody 0 r (fun i => (1-r) • u i) = reuleaux A
  rw [hRr]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    apply mem_iInter.mpr
    intro j
    apply hi (A j)
    · intro y hy
      apply mem_closedBall.mpr
      have hh := dist_triangle y 0 (A j)
      rw [dist_zero_left,hAn] at hh
      linarith [mem_closedBall.mp hy]
    · change dist (A i) (A j) ≤ 1
      by_cases he : i=j
      · simp [he]
      · exact (hA _ _ he).le
  · intro x hx
    obtain ⟨i,j,l,n,hij,hl,hn,hcomb⟩ := frame_wedge_cover hu x
    apply mem_iUnion.mpr
    refine ⟨i, fun z hz haz => ?_⟩
    have hc : A j = -(R/r) • B j := by dsimp [A,B]; rw [smul_smul]; congr 1; field_simp
    have hapos : 0 < inner ℝ (A i) (A i - A j) := by
      simp only [A, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, frame_inner hu hij]
      nlinarith only [sq_pos_of_pos hR]
    have hbpos : 0 ≤ inner ℝ (B j) (A i - A j) := by
      simp only [B,A,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu.1, frame_inner hu hij.symm]
      nlinarith only [mul_pos hr hR]
    apply wedge_mem_disk (l := l/R) (n := n/r) (div_nonneg hl hR.le) (div_nonneg hn hr.le)
      (div_nonneg hR.le hr.le) hc (hA i j hij) (hAB j) (mem_iInter.mp hx j) hapos hbpos
    · dsimp [A,B]
      rw [smul_smul,smul_smul,div_mul_cancel₀ _ hR.ne',mul_neg,div_mul_cancel₀ _ hr.ne',neg_smul]
      simpa [sub_eq_add_neg] using hcomb
    · exact hz (by simpa using hr.le)
    · exact haz
    · apply hz
      simp only [mem_closedBall,dist_zero_right,hBn,le_refl]

theorem eigenvalue_at_minRadius {u v : Fin 3 → Plane} (hu : IsEquilateralFrame u)
    (hv : ∀ i j, i ≠ j → dist (v i) (v j) = 1) (p : ℝ) :
    firstEigenvalue (radialCaps (1-1/Real.sqrt 3) u) p = firstEigenvalue (reuleaux v) p := by
  let a := fun i => (1/Real.sqrt 3) • u i
  obtain ⟨e,he⟩ := align_triangles (u := a) (v := v) (by
    intro i j
    by_cases h : i=j
    · simp [h]
    · exact (scaled_frame_dist hu h).trans (hv _ _ h).symm)
  have hpre : e ⁻¹' reuleaux v = reuleaux a := by
    ext x
    change (e x ∈ ⋂ i, closedBall (v i) 1) ↔ x ∈ ⋂ i, closedBall (a i) 1
    simp only [mem_iInter, mem_closedBall, ← he, e.dist_map]
  rw [radialCaps_at_minRadius hu]
  change firstEigenvalue (reuleaux a) p = _
  rw [← hpre]
  exact eigenvalue_preimage_rigid _ _ _

theorem radialCaps_at_half {u : Fin 3 → Plane} (hu : ∀ i, ‖u i‖ = 1) :
    radialCaps (1/2) u = closedBall 0 (1/2) := by
  refine Subset.antisymm ?_ (disk_subset_capBody _ _ _)
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  by_contra hx'
  have hn : 1/2 < ‖x‖ := by simpa [mem_closedBall] using hx'
  have hp : 0 < ‖x‖ := by linarith
  let n := ‖x‖⁻¹ • x
  have hnu : ‖n‖ = 1 := by simp [n, norm_smul_of_nonneg (inv_nonneg.mpr hp.le),hp.ne']
  have hnx : ‖x‖ • n = x := by simp [n, smul_smul, hp.ne']
  have h := Circumcontacts.cap_outer_direction (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) hn
    (hu i) hnu (hnx.symm ▸ hi)
  norm_num at h
  have hb := real_inner_le_norm n (u i)
  rw [hnu,hu] at hb
  linarith

open MeasureTheory Filter

open scoped Topology ContDiff

theorem dilate_trial {K : Set Plane} {s p q : ℝ} (hs : 0 < s) (hq : q ∈ trialValues K p) :
    s^p * q ∈ trialValues ((fun x : Plane => s • x) ⁻¹' K) p := by
  obtain ⟨f,hf0,hf,hsupp,rfl⟩ := hq
  let e := Homeomorph.smulOfNeZero (α := Plane) s hs.ne'
  refine ⟨fun x => f (s • x), ?_, hf.comp (show ContDiff ℝ ∞ (fun x : Plane => s • x) by fun_prop), ?_, ?_⟩
  · intro h
    apply hf0
    funext y
    obtain ⟨x,rfl⟩ := e.surjective y
    exact congrFun h x
  · change tsupport (f ∘ e) ⊆ interior (e ⁻¹' K)
    rw [tsupport_comp_eq_preimage, ← e.preimage_interior]
    exact preimage_mono hsupp
  · have scale (g : Plane → ℝ) : (∫ x, g (s • x)) = (s^2)⁻¹ * ∫ x, g x := by
      simpa [finrank_euclideanSpace] using Measure.integral_comp_smul_of_nonneg volume g s (hR := hs.le)
    have grad (x : Plane) : ‖fderiv ℝ (fun y : Plane => f (s • y)) x‖ ^ p =
        s^p * ‖fderiv ℝ f (s • x)‖ ^ p := by
      rw [fderiv_comp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hs, Real.mul_rpow hs.le (norm_nonneg _)]
    simp_rw [grad]
    rw [integral_const_mul, scale (fun y => ‖fderiv ℝ f y‖ ^ p), scale (fun y => |f y|^p)]
    field_simp

theorem dilate_eigenvalue_le {K : Set Plane} (hK : (interior K).Nonempty) {s : ℝ} (hs : 0 < s) (p : ℝ) :
    firstEigenvalue ((fun x : Plane => s • x) ⁻¹' K) p ≤ s^p * firstEigenvalue K p := by
  rw [mul_comm, ← div_le_iff₀ (Real.rpow_pos_of_pos hs p)]
  apply le_csInf (trialValues_nonempty hK p)
  intro q hq
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hs p),mul_comm q]
  refine csInf_le ?_ (dilate_trial hs hq)
  refine ⟨0, ?_⟩
  rintro _ ⟨f,_,_,_,rfl⟩
  exact div_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)

theorem radialCaps_subset_outer {r : ℝ} (hr : 0 ≤ r) (hh : r ≤ 1/2) {u : Fin 3 → Plane}
    (hu : ∀ i, ‖u i‖ = 1) : radialCaps r u ⊆ closedBall 0 (1-r) := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  by_contra h
  have hR : 0 ≤ 1-r := by linarith
  have hn : 1-r < ‖x‖ := by simpa [mem_closedBall] using h
  have hp : 0 < ‖x‖ := by linarith
  let n := ‖x‖⁻¹ • x
  have hnu : ‖n‖ = 1 := by simp [n, norm_smul_of_nonneg (inv_nonneg.mpr hp.le),hp.ne']
  have hnx : ‖x‖ • n = x := by simp [n, smul_smul, hp.ne']
  let z := -(r • n)
  have hz : dist (0:Plane) z = r := by simp [z,norm_smul_of_nonneg hr,hnu]
  have hxo (y : Plane) (hy : ‖y‖ ≤ 1-r) : y ∈ closedBall z 1 := by
    apply mem_closedBall.mpr
    have d := dist_triangle y 0 z
    rw [hz,dist_zero_right] at d
    linarith
  have hbad := hi z (fun y hy => hxo y (by have hyy := mem_closedBall.mp hy; rw [dist_zero_right] at hyy; linarith))
    (hxo _ (by simp [norm_smul_of_nonneg hR,hu]))
  have he : x-z = (‖x‖+r) • n := by rw [add_smul,hnx]; dsimp [z]; abel
  change dist x z ≤ 1 at hbad
  rw [dist_eq_norm,he,norm_smul_of_nonneg (add_nonneg hp.le hr),hnu,mul_one] at hbad
  linarith

theorem upper_endpoint_of_interior {u : Fin 3 → Plane} (hu : ∀ i, ‖u i‖ = 1) (p b : ℝ)
    (h : ∀ r : ℝ, 1-1/Real.sqrt 3 < r → r < 1/2 → firstEigenvalue (radialCaps r u) p ≤ b) :
    firstEigenvalue (radialCaps (1/2) u) p ≤ b := by
  rw [radialCaps_at_half hu]
  have hmin : 1-1/Real.sqrt 3 < 1/2 := by
    have hs : 0 < Real.sqrt 3 := by positivity
    have hlt : Real.sqrt 3 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))]
    have hh : (1/2:ℝ) < 1/Real.sqrt 3 := (lt_div_iff₀ hs).mpr (by linarith)
    linarith
  have hc : ContinuousAt (fun r : ℝ => (2*(1-r))^p * b) (1/2) := by
    apply ContinuousAt.mul _ continuousAt_const
    apply ContinuousAt.rpow_const (by fun_prop)
    left; norm_num
  have ht : Tendsto (fun r : ℝ => (2*(1-r))^p * b) (𝓝[<] (1/2:ℝ)) (𝓝 b) := by
    convert (hc.continuousWithinAt (s := Iio (1/2:ℝ))).tendsto using 2
    norm_num
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,
    (lt_mem_nhds hmin).filter_mono nhdsWithin_le_nhds] with r hhalf hlow
  change r < 1/2 at hhalf
  have hr : 0 < r := minRadius_pos.trans hlow
  have hs : 0 < 2*(1-r) := by linarith
  have hdiski : (interior (closedBall (0:Plane) (1-r))).Nonempty :=
    ⟨0,ball_subset_interior_closedBall (mem_ball_self (by linarith))⟩
  have hm := dilate_eigenvalue_le hdiski hs p
  have hpre : (fun x : Plane => (2*(1-r)) • x) ⁻¹' closedBall 0 (1-r) = closedBall 0 (1/2) := by
    ext x
    simpa only [mem_preimage,mem_closedBall,dist_zero_right,norm_smul_of_nonneg hs.le] using
      (show 2*(1-r)*‖x‖ ≤ 1-r ↔ ‖x‖ ≤ 1/2 by
        calc
          _ ↔ 2*(1-r)*‖x‖ ≤ (2*(1-r))*(1/2) := by ring_nf
          _ ↔ _ := mul_le_mul_iff_right₀ hs)
  rw [hpre] at hm
  apply hm.trans (mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hs.le p))
  apply le_trans _ (h r hlow hhalf)
  apply eigenvalue_antitone (radialCaps_subset_outer hr.le hhalf.le hu)
  exact ⟨0,interior_mono (disk_subset_capBody _ _ _)
    (ball_subset_interior_closedBall (mem_ball_self hr))⟩

theorem H2_of_strict_radii (h : ∀ r : ℝ, 1-1/Real.sqrt 3 < r → r < 1/2 →
    ∀ u : Fin 3 → Plane, IsEquilateralFrame u → ∀ v : Fin 3 → Plane,
    (∀ i j, i ≠ j → dist (v i) (v j) = 1) → ∀ p : ℝ, 1 < p →
    firstEigenvalue (radialCaps r u) p ≤ firstEigenvalue (reuleaux v) p) : H2 := by
  intro r hlo hhi u hunit hdist v hv p hp
  have hu : IsEquilateralFrame u := ⟨hunit,hdist⟩
  rcases hlo.eq_or_lt with hr | hr
  · subst r; exact (eigenvalue_at_minRadius hu hv p).le
  rcases hhi.eq_or_lt with hr' | hr'
  · subst r
    exact upper_endpoint_of_interior hunit p _ (fun s hs hs' => h s hs hs' u hu v hv p hp)
  · exact h r hr hr' u hu v hv p hp

end BlaschkeLebesgue.H2Endpoints

end

section

open Set Metric InnerProductGeometry

open scoped RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.Circumcontacts BlaschkeLebesgue.SectorTransplant

namespace BlaschkeLebesgue.Caps

noncomputable def capHalfAngle (r : ℝ) : ℝ := Real.arccos (1 / (2 * (1-r)^2) - 1)

theorem angle_lt_capHalfAngle {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) {u x : Plane}
    (hu : ‖u‖ = 1) (hx : x ∈ unitBallCap r u) (hrx : r < ‖x‖) :
    angle x u < capHalfAngle r := by
  let n := ‖x‖⁻¹ • x
  have hp := hr.trans_lt hrx
  have hn : ‖n‖ = 1 := by simp [n, norm_smul_of_nonneg (inv_nonneg.mpr hp.le), hp.ne']
  have hxray : ‖x‖ • n = x := by dsimp [n]; rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  have hdot := cap_outer_direction hr hr1 hrx hu hn (hxray.symm ▸ hx)
  have hupper : inner ℝ n u ≤ 1 := by simpa [hn, hu] using real_inner_le_norm n u
  have hlow : -1 ≤ 1 / (2*(1-r)^2)-1 := by
    linarith [show 0 ≤ 1 / (2*(1-r)^2) by positivity]
  rw [← hxray, angle_smul_left_of_pos n u hp, angle, hn, hu, one_mul, div_one]
  exact Real.arccos_lt_arccos hlow hdot hupper

theorem two_capHalfAngle_le_contact_angle {u : Fin 3 → Plane} (hu : ∀ i, ‖u i‖ = 1)
    (h0 : 0 ∈ convexHull ℝ (range u)) {r : ℝ} (hr : r < 1)
    (hd : ∀ i j, (1-r) * dist (u i) (u j) ≤ 1) {i j : Fin 3} (hij : i ≠ j) :
    2 * capHalfAngle r ≤ angle (u i) (u j) := by
  let θ := angle (u i) (u j)
  have hθ₀ : 0 ≤ θ := angle_nonneg _ _
  have hθπ : θ ≤ Real.pi := angle_le_pi _ _
  have hcos : Real.cos (θ/2) ≥ 0 := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have double := Real.cos_two_mul (θ / 2)
  rw [show 2*(θ/2) = θ by ring] at double
  have hc : Real.cos θ = inner ℝ (u i) (u j) := by simp [θ, cos_angle, hu]
  have hsum := norm_add_sq_real (u i) (u j)
  rw [hu i, hu j, ← hc, double] at hsum
  have hcosnorm : 2 * Real.cos (θ/2) = ‖u i + u j‖ := by
    apply (sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp
    nlinarith only [hsum]
  have hpair := pair_protection hu h0 (sub_pos.mpr hr) hd hij
  have h := Real.arccos_le_arccos (show Real.cos (θ/2) ≤ 1/(2*(1-r)^2)-1 by linarith)
  rw [Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])] at h
  change 2 * Real.arccos _ ≤ θ
  linarith

private lemma move_eq_linear (e : Plane ≃ᵃⁱ[ℝ] Plane) (h : e 0 = 0) (x : Plane) :
    e x = e.linearIsometryEquiv x := by simpa [h] using e.map_vadd (0 : Plane) x

theorem preimage_unitBallCap {e : Plane ≃ᵃⁱ[ℝ] Plane} (h : e 0 = 0)
    {u v : Plane} (ha : e u = v) (r : ℝ) :
    e ⁻¹' unitBallCap r v = unitBallCap r u := by
  have hcap (a : Plane) : capBody 0 r (fun _ => (1-r) • a) = unitBallCap r a := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact hi
    · exact fun hx => mem_iUnion.mpr ⟨0, hx⟩
  have hscaled : e ((1-r) • u) = (1-r) • v := by
    rw [move_eq_linear e h, map_smul, ← move_eq_linear e h, ha]
  simpa only [h, hscaled, hcap] using preimage_capBody e 0 r (fun _ => (1-r) • u)

theorem capDissection_subset_of_designated_sectors {ι : Type*} (D : Dissection ι)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    {u v : Fin 3 → Plane} (hv : ∀ k, ‖v k‖ = 1) (hzero : ∀ i, D.move i 0 = 0)
    (sector : Fin 3 → ι) (vertex : Fin 3 → Fin 3)
    (haxis : ∀ k, D.move (sector k) (u (vertex k)) = v k)
    (hwedge : ∀ k y, y ≠ 0 → angle y (v k) < capHalfAngle r →
      y ∈ D.move (sector k) '' D.piece (sector k))
    (i : ι) (x : Plane) (hi : x ∈ closure (D.piece i)) (hx : D.move i x ∈ radialCaps r v) :
    x ∈ radialCaps r u := by
  have hnorm : ‖D.move i x‖ = ‖x‖ := by rw [move_eq_linear _ (hzero i), LinearIsometryEquiv.norm_map]
  by_cases hxr : ‖x‖ ≤ r
  · exact disk_subset_capBody _ _ _ (by simpa [mem_closedBall] using hxr)
  obtain ⟨k, hk⟩ := mem_iUnion.mp hx
  have hrx : r < ‖D.move i x‖ := by simpa [hnorm] using lt_of_not_ge hxr
  have han := angle_lt_capHalfAngle hr hr1 (hv k) hk hrx
  have hwed := hwedge k (D.move i x) (norm_pos_iff.mp (hr.trans_lt hrx)) han
  have heq : i = sector k := by
    by_contra hne
    have hc : D.move i x ∈ closure (D.move i '' D.piece i) := by
      change (D.move i).toHomeomorph x ∈ closure ((D.move i).toHomeomorph '' D.piece i)
      rw [← (D.move i).toHomeomorph.image_closure]
      exact mem_image_of_mem _ hi
    have hd := (D.imagesDisjoint hne).closure_left
      ((D.move (sector k)).toHomeomorph.isOpenMap _ (D.isOpen _))
    exact Set.disjoint_left.mp hd hc hwed
  subst i
  apply mem_iUnion.mpr
  refine ⟨vertex k, ?_⟩
  have he := preimage_unitBallCap (hzero (sector k)) (haxis k) r
  change x ∈ unitBallCap r (u (vertex k))
  rw [← he]
  exact hk

end BlaschkeLebesgue.Caps

end

section

open Set Metric OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.Caps BlaschkeLebesgue.H2Endpoints

namespace BlaschkeLebesgue.CircularHexagons

def spindle (a b : Plane) : Set Plane :=
  {x | ∀ z, a ∈ closedBall z 1 → b ∈ closedBall z 1 → x ∈ closedBall z 1}

def radialFan (a b : Plane) : Set Plane := convexHull ℝ (insert 0 (spindle a b))

def circularHexagon (r : ℝ) (u : Fin 3 → Plane) : Set Plane :=
  {x | ∃ i j, i ≠ j ∧ x ∈ radialFan ((1-r) • u i) ((-r) • u j)}

theorem arc_mem_spindle {a b c x : Plane} {l n : ℝ}
    (ha : dist a c = 1) (hb : dist b c = 1) (hx : dist x c = 1)
    (hl : 0 ≤ l) (hn : 0 ≤ n) (hc : x-c = l • (a-c) + n • (b-c)) : x ∈ spindle a b :=
  fun _ haz hbz => minor_arc_mem_disk ha hb hx haz hbz hl hn hc

theorem spindle_subset_fan (a b : Plane) : spindle a b ⊆ radialFan a b :=
  (subset_insert _ _).trans (subset_convexHull _ _)

theorem fan_subset_disk {a b z : Plane} (h0 : (0:Plane) ∈ closedBall z 1)
    (ha : a ∈ closedBall z 1) (hb : b ∈ closedBall z 1) : radialFan a b ⊆ closedBall z 1 :=
  convexHull_min (insert_subset h0 (fun _ hx => hx z ha hb)) (convex_closedBall z 1)

theorem hexagon_subset_radialCaps {r : ℝ} (hr : 0 ≤ r) {u : Fin 3 → Plane}
    (hu : ∀ i, ‖u i‖ = 1) : circularHexagon r u ⊆ radialCaps r u := by
  rintro x ⟨i,j,_,hx⟩
  apply mem_iUnion.mpr
  refine ⟨i, fun z hz ha => fan_subset_disk (hz (mem_closedBall_self hr)) ha (hz ?_) hx⟩
  simp [mem_closedBall,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,hu]

theorem triangle_subset_fan {a b : Plane} {l n : ℝ} (hl : 0 ≤ l) (hn : 0 ≤ n) (hs : l+n ≤ 1) :
    l • a + n • b ∈ radialFan a b := by
  apply mem_convexHull_of_exists_fintype ![1-l-n,l,n] ![0,a,b]
  · intro i; fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_three]; ring
  · intro i; fin_cases i
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (fun _ ha _ => ha : a ∈ spindle a b)
    · exact mem_insert_of_mem _ (fun _ _ hb => hb : b ∈ spindle a b)
  · simp [Fin.sum_univ_three]

theorem wedge_mem_fan {a b c x : Plane} {l n k : ℝ}
    (hl : 0 ≤ l) (hn : 0 ≤ n) (hk : 0 ≤ k) (hc : c = -k • b)
    (ha : dist a c = 1) (hb : dist b c = 1) (hx : x ∈ closedBall c 1)
    (haPos : 0 < inner ℝ a (a-c)) (hbPos : 0 ≤ inner ℝ b (a-c))
    (hcomb : x = l • a + n • b) : x ∈ radialFan a b := by
  by_cases hs : l+n ≤ 1
  · exact hcomb ▸ triangle_subset_fan hl hn hs
  · exact spindle_subset_fan a b (fun _ haz hbz =>
      wedge_beyond_chord hl hn hk hc ha hb hx haPos hbPos hcomb (lt_of_not_ge hs) haz hbz)

theorem disk_subset_spindle (a b : Plane) :
    closedBall (midpoint ℝ a b) (dist a b ^ 2 / 8) ⊆ spindle a b := by
  intro x hx z ha hb
  have h := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq z a b
  have hza : dist z a ≤ 1 := (dist_comm z a) ▸ mem_closedBall.mp ha
  have hzb : dist z b ≤ 1 := (dist_comm z b) ▸ mem_closedBall.mp hb
  have hdz := dist_triangle x (midpoint ℝ a b) z
  rw [dist_comm (midpoint ℝ a b) z] at hdz
  apply mem_closedBall.mpr
  nlinarith only [h,hdz,mem_closedBall.mp hx,sq_nonneg (dist z (midpoint ℝ a b) - 1),
    sq_le_sq' (by linarith [dist_nonneg (x := z) (y := a)]) hza,
    sq_le_sq' (by linarith [dist_nonneg (x := z) (y := b)]) hzb]

theorem hexagon_interior_nonempty {r : ℝ} (hr : 0 ≤ r) (hh : r < 1/2) {u : Fin 3 → Plane}
    (hu : ∀ i, ‖u i‖ = 1) : (interior (circularHexagon r u)).Nonempty := by
  let a := (1-r) • u 0
  let b := (-r) • u 1
  have hne : a ≠ b := by
    intro h
    have h' := congrArg norm h
    simp [a,b,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,abs_of_nonneg (by linarith : 0 ≤ 1-r),hu] at h'
    linarith
  have hsub : spindle a b ⊆ circularHexagon r u := fun _ hx => ⟨0,1,by decide, spindle_subset_fan a b hx⟩
  apply Nonempty.mono (interior_mono ((disk_subset_spindle a b).trans hsub))
  refine ⟨_, ball_subset_interior_closedBall (mem_ball_self ?_)⟩
  exact div_pos (sq_pos_of_pos (dist_pos.mpr hne)) (by norm_num)

theorem hexagon_at_minRadius {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) :
    circularHexagon (1-1/Real.sqrt 3) u = reuleaux (fun i => (1/Real.sqrt 3) • u i) := by
  apply Subset.antisymm
  · exact (hexagon_subset_radialCaps minRadius_pos.le hu.1).trans (radialCaps_at_minRadius hu).subset
  intro x hx
  let R := 1/Real.sqrt 3
  let r := 1-R
  have hR : 0 < R := by dsimp [R]; positivity
  have hr : 0 < r := minRadius_pos
  have hrR : r+R = 1 := by dsimp [r]; ring
  have hRr : 1-r=R := by linarith
  let A := fun i => R • u i
  let B := fun i => (-r) • u i
  obtain ⟨i,j,l,n,hij,hl,hn,hcomb⟩ := frame_wedge_cover hu x
  have hA : dist (A i) (A j) = 1 := by
    dsimp [A]
    rw [dist_eq_norm,← smul_sub,norm_smul_of_nonneg hR.le,← dist_eq_norm,hu.2 _ _ hij]
    dsimp [R]; field_simp
  have hAB : dist (B j) (A j) = 1 := by
    rw [dist_eq_norm,show B j - A j = -(u j) by dsimp [B,A]; rw [← sub_smul,show -r-R = -1 by linarith, neg_one_smul]]
    simp [hu.1]
  have hc : A j = -(R/r) • B j := by dsimp [A,B]; rw [smul_smul]; congr 1; field_simp
  have hapos : 0 < inner ℝ (A i) (A i - A j) := by
    simp only [A, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, frame_inner hu hij]
    nlinarith only [sq_pos_of_pos hR]
  have hbpos : 0 ≤ inner ℝ (B j) (A i - A j) := by
    simp only [B,A,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu.1, frame_inner hu hij.symm]
    nlinarith only [mul_pos hr hR]
  refine ⟨i,j,hij,?_⟩
  change x ∈ radialFan ((1-r) • u i) (B j)
  rw [hRr]
  apply wedge_mem_fan (l := l/R) (n := n/r) (div_nonneg hl hR.le) (div_nonneg hn hr.le)
    (div_nonneg hR.le hr.le) hc hA hAB (mem_iInter.mp hx j) hapos hbpos
  dsimp [A,B]
  rw [smul_smul,smul_smul,div_mul_cancel₀ _ hR.ne',mul_neg,div_mul_cancel₀ _ hr.ne',neg_smul]
  simpa [sub_eq_add_neg] using hcomb

theorem H2_of_hexagon_comparison (h : ∀ u : Fin 3 → Plane, IsEquilateralFrame u →
    ∀ p : ℝ, 1 < p → ∀ r : ℝ, 1-1/Real.sqrt 3 < r → r < 1/2 →
      firstEigenvalue (circularHexagon r u) p ≤ firstEigenvalue (circularHexagon (1-1/Real.sqrt 3) u) p) : H2 := by
  apply H2_of_strict_radii
  intro r hlow hhi u hu v hv p hp
  have hr := minRadius_pos.trans hlow
  apply (eigenvalue_antitone (hexagon_subset_radialCaps hr.le hu.1) (hexagon_interior_nonempty hr.le hhi hu.1) p).trans
  apply (h u hu p hp r hlow hhi).trans
  rw [hexagon_at_minRadius hu, ← radialCaps_at_minRadius hu]
  exact (eigenvalue_at_minRadius hu hv p).le

theorem image_spindle (e : Plane ≃ₗᵢ[ℝ] Plane) (a b : Plane) :
    e '' spindle a b = spindle (e a) (e b) := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  simp only [Set.mem_image,e.injective.eq_iff,exists_eq_right]
  constructor
  · intro h z ha hb
    obtain ⟨z,rfl⟩ := e.surjective z
    simp only [mem_closedBall,e.dist_map] at ha hb ⊢
    exact h z ha hb
  · intro h z ha hb
    have h' := h (e z) (by simpa only [mem_closedBall,e.dist_map] using ha) (by simpa only [mem_closedBall,e.dist_map] using hb)
    simpa only [mem_closedBall,e.dist_map] using h'

theorem image_radialFan (e : Plane ≃ₗᵢ[ℝ] Plane) (a b : Plane) :
    e '' radialFan a b = radialFan (e a) (e b) := by
  unfold radialFan
  calc
    _ = convexHull ℝ (e '' insert 0 (spindle a b)) := e.toLinearEquiv.toLinearMap.image_convexHull _
    _ = _ := by rw [image_insert_eq, e.map_zero,image_spindle]

end BlaschkeLebesgue.CircularHexagons

end

section

open Set Metric OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.Caps BlaschkeLebesgue.H2Endpoints

open BlaschkeLebesgue.SectorTransplant InnerProductGeometry

open BlaschkeLebesgue.CircularHexagons

namespace BlaschkeLebesgue.FullComparison

structure AxisSectors (u v : Fin 3 → Plane) (α : ℝ) (n : ℕ) extends Dissection (Fin n) where
  fixesOrigin : ∀ i, move i 0 = 0
  sector : Fin 3 → Fin n
  vertex : Fin 3 → Fin 3
  axis : ∀ k, move (sector k) (u (vertex k)) = v k
  wedge : ∀ k y, y ≠ 0 → angle y (v k) < α → y ∈ move (sector k) '' piece (sector k)
  seam : ∀ i j x, x ∈ closure (piece i) → x ∈ closure (piece j) →
    ∃ (L : FrameIsometry) (σ : Equiv.Perm (Fin 3)),
      (∀ k, L (v k) = v (σ k)) ∧ L (move i x) = move j x

def ThreeAxisDissections : Prop :=
  ∀ u : Fin 3 → Plane, (∀ i, ‖u i‖ = 1) → Function.Injective u →
  ∀ α : ℝ, 0 ≤ α → (∀ i j, i ≠ j → 2*α ≤ angle (u i) (u j)) →
    ∃ v, IsEquilateralFrame v ∧ ∃ n, Nonempty (AxisSectors u v α n)

theorem capDissections_of_threeAxis (h : ThreeAxisDissections) : HasAngularDissections := by
  intro r hlo hhi u hu h0 hd
  have hr : 0 ≤ r := (minRadius_pos.trans hlo).le
  have hr1 : r < 1 := by linarith
  obtain ⟨v, hv, n, ⟨D⟩⟩ := h u hu
    (BlaschkeLebesgue.Circumcontacts.contact_directions_injective hu h0 (by linarith : 1/2 < 1-r) hd)
    (capHalfAngle r) (Real.arccos_nonneg _) (fun _ _ hij => two_capHalfAngle_le_contact_angle hu h0 hr1 hd hij)
  exact ⟨v, hv, n, ⟨⟨D.toDissection, D.seam, capDissection_subset_of_designated_sectors
    D.toDissection hr hr1 hv.1 D.fixesOrigin D.sector D.vertex D.axis D.wedge⟩⟩⟩

end BlaschkeLebesgue.FullComparison

end

section

open Set Metric Function

open scoped RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.Caps BlaschkeLebesgue.PlanarArcs BlaschkeLebesgue.AngularTiling

namespace BlaschkeLebesgue.PolarFrame

noncomputable def frame (c : ℝ) (i : Fin 3) : Plane := ray (c + (i.val:ℝ)*(2*Real.pi/3))

theorem inner_ray (s t : ℝ) : inner ℝ (ray s) (ray t) = Real.cos (t-s) := by
  have hn (q : ℝ) : ray q ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_ray]; norm_num)
  rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm, norm_ray, norm_ray, mul_one, mul_one,
    angle_eq_phase (hn s) (hn t), phase_ray, phase_ray, Real.cos_abs, Real.Angle.cos_toReal,
    ← Real.Angle.coe_sub, Real.Angle.cos_coe]

theorem frame_equilateral (c : ℝ) : IsEquilateralFrame (frame c) := by
  refine ⟨fun i => norm_ray _, fun i j hij => ?_⟩
  have hcos : Real.cos (2*Real.pi/3) = -(1/2:ℝ) := by
    rw [show 2*Real.pi/3 = Real.pi-Real.pi/3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hcos' : Real.cos (4*Real.pi/3) = -(1/2:ℝ) := by
    rw [show 4*Real.pi/3 = -(2*Real.pi/3)+2*Real.pi by ring, Real.cos_add_two_pi, Real.cos_neg, hcos]
  have h : inner ℝ (frame c i) (frame c j) = -(1/2:ℝ) := by
    unfold frame
    rw [inner_ray]
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals norm_num [Fin.val_zero, Fin.val_one]
    · convert hcos using 2
    · convert hcos' using 2
      ring
    · convert hcos using 2
    · convert hcos using 2
      ring
    · convert hcos' using 2
      ring
    · convert (Real.cos_neg _).trans hcos using 2
      ring
  have hs := norm_sub_sq_real (frame c i) (frame c j)
  rw [h, show ‖frame c i‖ = 1 from norm_ray _, show ‖frame c j‖ = 1 from norm_ray _,
    ← dist_eq_norm] at hs
  nlinarith only [hs, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3,
    dist_nonneg (x := frame c i) (y := frame c j)]

theorem mem_frame_orbit (c : ℝ) (k : ℤ) : ray (c+k*(2*Real.pi/3)) ∈ range (frame c) := by
  have hb : 0 ≤ k % 3 ∧ k % 3 < 3 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have hm : (k:ℝ) = ((k%3:ℤ):ℝ) + 3*((k/3:ℤ):ℝ) := by
    exact_mod_cast (show k = k%3+3*(k/3) by omega)
  have he : c+k*(2*Real.pi/3) = (c+(k%3:ℤ)*(2*Real.pi/3)) + (k/3:ℤ)*(2*Real.pi) := by
    linear_combination (2*Real.pi/3) * hm
  rw [he, ray_add_period]
  have cases : k%3 = 0 ∨ k%3 = 1 ∨ k%3 = 2 := by omega
  rcases cases with hk | hk | hk
  · exact ⟨0, by simp [frame, hk]⟩
  · exact ⟨1, by simp [frame, hk]⟩
  · exact ⟨2, by norm_num [frame, hk]⟩

theorem perm_of_frame_membership {c : ℝ} (L : FrameIsometry)
    (hmap : ∀ i, L (frame c i) ∈ range (frame c)) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i, L (frame c i) = frame c (σ i) := by
  classical
  choose f hf using hmap
  have hinj : Injective (frame c) := by
    intro i j he
    by_contra hn
    have d := (frame_equilateral c).2 _ _ hn
    rw [he, dist_self] at d
    linarith [Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)]
  have fi : Injective f := fun i j he => hinj (L.injective ((hf i).symm.trans ((congrArg _ he).trans (hf j))))
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp fi), fun i => (hf i).symm⟩

set_option maxHeartbeats 550000 in
theorem realize_dihedral {c s t : ℝ} (h : Dihedral c (Real.pi/3) s t) :
    ∃ (L : FrameIsometry) (σ : Equiv.Perm (Fin 3)), (∀ i, L (frame c i) = frame c (σ i)) ∧
      L (ray s) = ray t := by
  obtain ⟨k, h | h⟩ := h
  · let L := turn (k*(2*Real.pi/3))
    have hmem (i : Fin 3) : L (frame c i) ∈ range (frame c) := by
      simp only [L, frame, turn_ray]
      have he : k*(2*Real.pi/3)+(c+(i.val:ℝ)*(2*Real.pi/3)) =
          c + ((k + (i.val:ℤ):ℤ):ℝ)*(2*Real.pi/3) := by push_cast; ring
      rw [he]
      exact mem_frame_orbit c _
    obtain ⟨σ,hσ⟩ := perm_of_frame_membership L hmem
    exact ⟨L, σ, hσ, (turn_ray _ _).trans (congrArg ray (by rw [h]; ring))⟩
  · let L := mirror.trans (turn (2*c + k*(2*Real.pi/3)))
    have hmem (i : Fin 3) : L (frame c i) ∈ range (frame c) := by
      simp only [L, LinearIsometryEquiv.trans_apply, frame, mirror_ray, turn_ray]
      have he : 2*c + k*(2*Real.pi/3) + -(c+(i.val:ℝ)*(2*Real.pi/3)) =
          c + ((k - (i.val:ℤ):ℤ):ℝ)*(2*Real.pi/3) := by push_cast; ring
      rw [he]
      exact mem_frame_orbit c _
    obtain ⟨σ,hσ⟩ := perm_of_frame_membership L hmem
    refine ⟨L, σ, hσ, ?_⟩
    simp only [L, LinearIsometryEquiv.trans_apply, mirror_ray, turn_ray, h]
    congr 1
    ring

end BlaschkeLebesgue.PolarFrame

end

section

open Set Metric MeasureTheory Filter Function

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.PlanarArcs BlaschkeLebesgue.PolarFrame

open BlaschkeLebesgue.AngularTiling BlaschkeLebesgue.SectorTransplant

open BlaschkeLebesgue.FullComparison BlaschkeLebesgue.Caps

namespace BlaschkeLebesgue.SectorCertificate

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable {n : ℕ} {c : ℝ}

private theorem cut_bounds {f : Fin (n+1) → ℝ} (hf : Monotone f) (hz : f 0 = 0)
    (he : f (Fin.last n) = 2*Real.pi) (i : Fin (n+1)) : f i ∈ Icc 0 (2*Real.pi) := by
  exact ⟨hz ▸ hf (Fin.zero_le i), he ▸ hf (Fin.le_last i)⟩

noncomputable def tiled (A : Certificate n (2*Real.pi) c (Real.pi/3)) : Dissection (Fin n) := by
  let a (i : Fin n) := A.actual i.castSucc
  let b (i : Fin n) := A.reference (A.assign i).castSucc
  let w (i : Fin n) := A.actual i.succ - a i
  have ea (i : Fin n) : a i+w i = A.actual i.succ := by dsimp [w]; ring
  have eb (i : Fin n) : b i+w i = A.reference (A.assign i).succ := by
    dsimp [b,w,a]; linarith [A.length_eq i]
  refine dissection a b w (fun i => ⟨(cut_bounds A.actual_mono A.actual_zero A.actual_end _).1, ?_⟩)
    (fun i => ⟨(cut_bounds A.reference_mono A.reference_zero A.reference_end _).1, ?_⟩) ?_ ?_ ?_ ?_
  · rw [ea]; exact (cut_bounds A.actual_mono A.actual_zero A.actual_end _).2
  · rw [eb]; exact (cut_bounds A.reference_mono A.reference_zero A.reference_end _).2
  · intro i j hij
    simpa only [a, ea] using Certificate.open_disjoint A.actual A.actual_mono hij
  · intro i j hij
    simpa only [b, eb] using Certificate.open_disjoint A.reference A.reference_mono (A.assign.injective.ne hij)
  · intro t ht
    obtain ⟨i,_,hi⟩ := A.actual_cover (by positivity) ht
    exact ⟨i, by simpa only [ea] using hi⟩
  · intro t ht
    obtain ⟨i,_,hi⟩ := A.reference_cover (by positivity) ht
    exact ⟨i, by simpa only [eb] using hi⟩

theorem tiled_piece (A : Certificate n (2*Real.pi) c (Real.pi/3)) (i : Fin n) :
    (tiled A).piece i = sector (A.actual i.castSucc) (A.actual i.succ) := by
  change sector _ (_+(_-_)) = _
  congr 1
  ring

theorem tiled_move (A : Certificate n (2*Real.pi) c (Real.pi/3)) (i : Fin n) :
    (tiled A).move i = (turn (A.reference (A.assign i).castSucc - A.actual i.castSucc)).toAffineIsometryEquiv := rfl

theorem tiled_image (A : Certificate n (2*Real.pi) c (Real.pi/3)) (i : Fin n) :
    (tiled A).move i '' (tiled A).piece i =
      sector (A.reference (A.assign i).castSucc) (A.reference (A.assign i).succ) := by
  rw [tiled_piece, tiled_move]
  change turn _ '' sector _ _ = _
  rw [turn_image_sector]
  congr 1 <;> linarith [A.length_eq i]

private theorem chart_identifications {x y : ℝ} (hx : x ∈ Icc 0 (2*Real.pi))
    (hy : y ∈ Icc 0 (2*Real.pi)) (he : (x : Real.Angle) = y) :
    x=y ∨ x=0 ∧ y=2*Real.pi ∨ x=2*Real.pi ∧ y=0 := by
  have eqco {s t : ℝ} (hs : s ∈ Ico 0 (2*Real.pi)) (ht : t ∈ Ico 0 (2*Real.pi))
      (h : (s : Real.Angle) = t) : s=t :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 2*Real.pi) (a := 0)
      (by simpa using hs) (by simpa using ht)).mp h
  have hz : (0:ℝ) ∈ Ico 0 (2*Real.pi) := ⟨le_rfl,by positivity⟩
  rcases hx.2.lt_or_eq with h | h <;> rcases hy.2.lt_or_eq with h' | h'
  · exact Or.inl (eqco ⟨hx.1,h⟩ ⟨hy.1,h'⟩ he)
  · exact Or.inr (Or.inl ⟨eqco ⟨hx.1,h⟩ hz (by simpa [h'] using he),h'⟩)
  · exact Or.inr (Or.inr ⟨h,eqco ⟨hy.1,h'⟩ hz (by simpa [h] using he.symm)⟩)
  · exact Or.inl (h.trans h'.symm)

theorem tiled_seam (A : Certificate n (2*Real.pi) c (Real.pi/3)) (i j : Fin n) (x : Plane)
    (hi : x ∈ closure ((tiled A).piece i)) (hj : x ∈ closure ((tiled A).piece j)) :
    ∃ (L : FrameIsometry) (σ : Equiv.Perm (Fin 3)),
      (∀ k, L (frame c k) = frame c (σ k)) ∧ L ((tiled A).move i x) = (tiled A).move j x := by
  by_cases hx : x = 0
  · refine ⟨1, Equiv.refl _, fun _ => rfl, ?_⟩
    simp [hx,tiled_move]
  rw [tiled_piece] at hi hj
  obtain ⟨s,hs,hps⟩ := mem_closed_sector_of_mem_closure hx hi
  obtain ⟨t,ht,hpt⟩ := mem_closed_sector_of_mem_closure hx hj
  have bounds {k : Fin n} {z : ℝ} (hz : z ∈ Icc (A.actual k.castSucc) (A.actual k.succ)) :
      z ∈ Icc 0 (2*Real.pi) :=
    ⟨(cut_bounds A.actual_mono A.actual_zero A.actual_end _).1.trans hz.1,
      hz.2.trans (cut_bounds A.actual_mono A.actual_zero A.actual_end _).2⟩
  have hD := A.seam hs ht (chart_identifications (bounds hs) (bounds ht) (hps.trans hpt.symm))
  obtain ⟨L,σ,hσ,hL⟩ := realize_dihedral hD
  have hm (k : Fin n) {z : ℝ} (hz : (z:Real.Angle) = phase x) :
      (tiled A).move k x = ‖x‖ • ray (A.move k z) := by
    rw [tiled_move]
    change turn _ x = _
    conv_lhs => rw [eq_norm_smul_ray hz.symm]
    rw [map_smul,turn_ray, Certificate.move, add_comm z]
  refine ⟨L,σ,hσ,?_⟩
  rw [hm i hps,hm j hpt,map_smul,hL]

end BlaschkeLebesgue.SectorCertificate

end

section

open Set Metric MeasureTheory Filter Function

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.PlanarArcs BlaschkeLebesgue.PolarFrame

open BlaschkeLebesgue.AngularTiling BlaschkeLebesgue.SectorTransplant

open BlaschkeLebesgue.FullComparison BlaschkeLebesgue.Caps

open BlaschkeLebesgue.SectorCertificate

namespace BlaschkeLebesgue.SectorCoordinates

noncomputable def axes (g h : ℝ) (k : Fin 3) : Plane := ray (g/2 + ![0,g,g+h] k)

noncomputable def ofGaps {g h α : ℝ} (A : ThreeGapTiling g h) (ha : α ≤ g/2) :
    AxisSectors (axes g h) (frame (g/2)) α 15 where
  toDissection := tiled A.data
  fixesOrigin i := by rw [tiled_move]; change turn _ 0 = 0; exact map_zero _
  sector := A.cap
  vertex := id
  axis k := by
    rw [tiled_move]
    change turn _ (ray _) = ray _
    rw [turn_ray, A.actual_left, A.reference_left]
    simp only [id_eq]
    congr 1
    ring
  wedge k y hy hyang := by
    rw [tiled_image, A.reference_left, A.reference_right]
    let q := (k.val:ℝ)*(2*Real.pi/3)
    have hy' : InnerProductGeometry.angle y (ray (g/2+q)) < g/2 := hyang.trans_le ha
    change y ∈ sector q (q+g)
    simpa only [show g/2+q-g/2=q by ring, show g/2+q+g/2=q+g by ring]
      using wedge_subset hy hy'
  seam := tiled_seam A.data

noncomputable def pullback {ι : Type*} (D : Dissection ι) (e : Plane ≃ᵃⁱ[ℝ] Plane) :
    Dissection ι := by
  let S (i : ι) := e ⁻¹' D.piece i
  let f (i : ι) := e.trans (D.move i)
  have imgs (i : ι) : f i '' S i = D.move i '' D.piece i := by
    change (D.move i ∘ e) '' (e ⁻¹' D.piece i) = _
    rw [Set.image_comp, image_preimage_eq _ e.surjective]
  refine ⟨S, f, fun i => (D.isOpen i).preimage e.continuous,
    fun i j hij => (D.disjoint hij).preimage e, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    change Disjoint (f i '' S i) (f j '' S j)
    rw [imgs, imgs]
    exact D.imagesDisjoint hij
  · change ⋃ i, closure (e.toHomeomorph ⁻¹' D.piece i) = univ
    simp_rw [← e.toHomeomorph.preimage_closure]
    rw [← preimage_iUnion,D.closuresCover,preimage_univ]
  · have hp := (rigid_measurePreserving e).quasiMeasurePreserving.tendsto_ae.eventually D.coverAE
    filter_upwards [hp] with x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,hi⟩
  · simpa only [imgs] using D.imagesCoverAE

theorem pullback_image {ι : Type*} (D : Dissection ι) (e : Plane ≃ᵃⁱ[ℝ] Plane) (i : ι) :
    (pullback D e).move i '' (pullback D e).piece i = D.move i '' D.piece i := by
  change (D.move i ∘ e) '' (e ⁻¹' D.piece i) = _
  rw [Set.image_comp, image_preimage_eq _ e.surjective]

noncomputable def changeAxes {n : ℕ} {u v u' : Fin 3 → Plane} {α : ℝ}
    (D : AxisSectors u v α n) (L : FrameIsometry) (σ : Equiv.Perm (Fin 3))
    (hu : ∀ k, L (u k) = u' (σ k)) : AxisSectors u' v α n where
  toDissection := pullback D.toDissection L.symm.toAffineIsometryEquiv
  fixesOrigin i := by
    change D.move i (L.symm 0) = 0
    rw [map_zero, D.fixesOrigin]
  sector := D.sector
  vertex k := σ (D.vertex k)
  axis k := by
    change D.move (D.sector k) (L.symm (u' (σ (D.vertex k)))) = _
    rw [← hu, LinearIsometryEquiv.symm_apply_apply, D.axis]
  wedge k y hy ha := by
    rw [pullback_image]
    exact D.wedge k y hy ha
  seam i j x hi hj := by
    change x ∈ closure (L.symm.toHomeomorph ⁻¹' D.piece i) at hi
    change x ∈ closure (L.symm.toHomeomorph ⁻¹' D.piece j) at hj
    rw [← L.symm.toHomeomorph.preimage_closure] at hi hj
    exact D.seam i j (L.symm x) hi hj

end BlaschkeLebesgue.SectorCoordinates

end

section

open Set Metric InnerProductGeometry

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.PlanarArcs

namespace BlaschkeLebesgue.AxisNormalization

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private structure Presentation (u : Fin 3 → Plane) (a b d : ℝ) where
  motion : Plane ≃ₗᵢ[ℝ] Plane
  vertices : Equiv.Perm (Fin 3)
  atZero : motion (ray 0) = u (vertices 0)
  atFirst : motion (ray a) = u (vertices 1)
  atSecond : motion (ray (a+b)) = u (vertices 2)
  first_pos : 0 < a
  second_pos : 0 < b
  third_pos : 0 < d
  total : a+b+d = 2*Real.pi

private noncomputable def reindex (f : Fin 3 → Fin 3) (hf : Function.Bijective f) := Equiv.ofBijective f hf

private theorem ray_sub_period (x : ℝ) : ray (x - 2*Real.pi) = ray x := by
  simpa [sub_eq_add_neg] using ray_add_period x (-1 : ℤ)

private noncomputable def rotate {u : Fin 3 → Plane} {a b d : ℝ} (P : Presentation u a b d) :
    Presentation u b d a where
  motion := (turn a).trans P.motion
  vertices := (reindex ![1,2,0] (by decide)).trans P.vertices
  atZero := by
    change P.motion (turn a (ray 0)) = u (P.vertices 1)
    simpa [turn_ray] using P.atFirst
  atFirst := by
    change P.motion (turn a (ray b)) = u (P.vertices 2)
    rw [turn_ray, P.atSecond]
  atSecond := by
    change P.motion (turn a (ray (b+d))) = u (P.vertices 0)
    rw [turn_ray, ← add_assoc, P.total]
    have he := ray_add_period 0 (1:ℤ)
    simpa using (congrArg P.motion (by simpa using he : ray (2*Real.pi) = ray 0)).trans P.atZero
  first_pos := P.second_pos
  second_pos := P.third_pos
  third_pos := P.first_pos
  total := by linarith [P.total]

private noncomputable def flip {u : Fin 3 → Plane} {a b d : ℝ} (P : Presentation u a b d) :
    Presentation u a d b where
  motion := (mirror.trans (turn a)).trans P.motion
  vertices := (reindex ![1,0,2] (by decide)).trans P.vertices
  atZero := by
    change P.motion (turn a (mirror (ray 0))) = u (P.vertices 1)
    simpa [mirror_ray, turn_ray] using P.atFirst
  atFirst := by
    change P.motion (turn a (mirror (ray a))) = u (P.vertices 0)
    simpa [mirror_ray, turn_ray] using P.atZero
  atSecond := by
    change P.motion (turn a (mirror (ray (a+d)))) = u (P.vertices 2)
    rw [mirror_ray,turn_ray,show a + -(a+d) = (a+b) - 2*Real.pi by linarith [P.total],
      ray_sub_period, P.atSecond]
  first_pos := P.first_pos
  second_pos := P.third_pos
  third_pos := P.second_pos
  total := by linarith [P.total]

private theorem sort_gaps {u : Fin 3 → Plane} {a b d : ℝ} (P : Presentation u a b d) :
    ∃ A B D, A ≤ B ∧ B ≤ D ∧ Nonempty (Presentation u A B D) := by
  have place {x y z : ℝ} (Q : Presentation u x y z) (hy : x ≤ y) (hz : x ≤ z) :
      ∃ A B D, A ≤ B ∧ B ≤ D ∧ Nonempty (Presentation u A B D) := by
    rcases le_total y z with h | h
    · exact ⟨x,y,z,hy,h,⟨Q⟩⟩
    · exact ⟨x,z,y,hz,h,⟨flip Q⟩⟩
  rcases le_total a b with h | h
  · rcases le_total a d with h' | h'
    · exact place P h h'
    · exact place (rotate (rotate P)) h' (h'.trans h)
  · rcases le_total b d with h' | h'
    · exact place (rotate P) h' h
    · exact place (rotate (rotate P)) (h'.trans h) h'

private theorem initial_presentation {u : Fin 3 → Plane} (hu : ∀ k, ‖u k‖ = 1)
    (hinj : Function.Injective u) :
    ∃ a b d, Nonempty (Presentation u a b d) := by
  let θ := (phase (u 0)).toReal
  have unitRay (i : Fin 3) {t : ℝ} (he : phase (u i) = (t : Real.Angle)) : ray t = u i := by
    simpa only [hu, one_smul] using (eq_norm_smul_ray he).symm
  have base : ray θ = u 0 := unitRay 0 (Real.Angle.coe_toReal _).symm
  have lift (i : Fin 3) :
      ∃ s ∈ Ico 0 (2*Real.pi), ray (θ+s) = u i := by
    have hall : phase (u i) - (θ : Real.Angle) ∈ ((↑) : ℝ → Real.Angle) '' Ico 0 (0+2*Real.pi) :=
      (AddCircle.coe_image_Ico_eq (2*Real.pi) 0).symm ▸ mem_univ _
    obtain ⟨s, hs, he⟩ := hall
    refine ⟨s, by simpa using hs, unitRay i ?_⟩
    rw [Real.Angle.coe_add, he]
    abel
  obtain ⟨s, hs, h1⟩ := lift 1
  obtain ⟨t, ht, h2⟩ := lift 2
  have nonzero (i : Fin 3) (hi : i ≠ 0) {z : ℝ} (he : ray (θ+z) = u i) : z ≠ 0 := by
    intro hz
    rw [hz, add_zero, base] at he
    exact hi (hinj he.symm)
  have hs' : 0 < s := lt_of_le_of_ne hs.1 (nonzero 1 (by decide) h1).symm
  have ht' : 0 < t := lt_of_le_of_ne ht.1 (nonzero 2 (by decide) h2).symm
  have hne : s ≠ t := by
    intro h
    have eq : u 1 = u 2 := by rw [← h1, ← h2, h]
    exact (by decide : (1:Fin 3) ≠ 2) (hinj eq)
  have make (x y : ℝ) (σ : Equiv.Perm (Fin 3)) (h0 : σ 0 = 0)
      (hσx : ray (θ+x) = u (σ 1)) (hσy : ray (θ+y) = u (σ 2))
      (hx : 0 < x) (hxy : x < y) (hy : y < 2*Real.pi) :
      Nonempty (Presentation u x (y-x) (2*Real.pi-y)) := by
    refine ⟨⟨turn θ, σ, ?_, ?_, ?_, hx, sub_pos.mpr hxy, sub_pos.mpr hy, by ring⟩⟩
    · simpa [turn_ray, h0] using base
    · simpa only [turn_ray] using hσx
    · simp only [turn_ray, add_sub_cancel]
      convert hσy using 2
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨s,t-s,2*Real.pi-t,make s t (Equiv.refl _) rfl h1 h2 hs' h ht.2⟩
  · exact ⟨t,s-t,2*Real.pi-s,make t s (reindex ![0,2,1] (by decide)) rfl h2 h1 ht' h hs.2⟩

structure NormalizedAxes (u : Fin 3 → Plane) (α : ℝ) where
  g₀ : ℝ
  g₁ : ℝ
  g₂ : ℝ
  first_pos : 0 < g₀
  first_le_second : g₀ ≤ g₁
  second_le_third : g₁ ≤ g₂
  total : g₀+g₁+g₂ = 2*Real.pi
  aperture : α ≤ g₀/2
  place : Plane ≃ₗᵢ[ℝ] Plane
  vertex : Equiv.Perm (Fin 3)
  maps : ∀ i : Fin 3, place (ray (g₀/2 + ![0,g₀,g₀+g₁] i)) = u (vertex i)

theorem normalize_axes {u : Fin 3 → Plane} (hu : ∀ k, ‖u k‖ = 1) (hinj : Function.Injective u)
    {α : ℝ} (hsep : ∀ i j, i ≠ j → 2*α ≤ angle (u i) (u j)) : Nonempty (NormalizedAxes u α) := by
  obtain ⟨a,b,d,⟨P⟩⟩ := initial_presentation hu hinj
  obtain ⟨g₀,g₁,g₂,h01,h12,⟨Q⟩⟩ := sort_gaps P
  have ray_ne (s : ℝ) : ray s ≠ 0 := by intro he; simpa [he] using norm_ray s
  have hang := angle_eq_phase (ray_ne 0) (ray_ne g₀)
  rw [phase_ray, phase_ray, Real.Angle.coe_zero, sub_zero,
    Real.Angle.abs_toReal_coe_eq_self_iff.mpr ⟨Q.first_pos.le, by linarith [Q.total, Real.pi_pos]⟩] at hang
  have hlow := hsep _ _ (Q.vertices.injective.ne (by decide : (0:Fin 3) ≠ 1))
  have himage : angle (Q.motion (ray 0)) (Q.motion (ray g₀)) = angle (ray 0) (ray g₀) :=
    Q.motion.toLinearIsometry.angle_map _ _
  rw [← Q.atZero, ← Q.atFirst, himage, hang] at hlow
  refine ⟨⟨g₀,g₁,g₂,Q.first_pos,h01,h12,Q.total,by linarith,
    (turn (-(g₀/2))).trans Q.motion, Q.vertices, ?_⟩⟩
  intro i
  change Q.motion (turn _ (ray _)) = _
  rw [turn_ray, neg_add_cancel_left]
  fin_cases i
  · exact Q.atZero
  · exact Q.atFirst
  · exact Q.atSecond

end BlaschkeLebesgue.AxisNormalization

end

section

open BlaschkeLebesgue.AngularTiling BlaschkeLebesgue.PolarFrame BlaschkeLebesgue.SectorCoordinates

open BlaschkeLebesgue.AxisNormalization BlaschkeLebesgue.Caps BlaschkeLebesgue.FullComparison

namespace BlaschkeLebesgue.CompleteH1

theorem three_axis_dissections : ThreeAxisDissections := by
  intro u hu hinj α _ hgap
  obtain ⟨N⟩ := normalize_axes hu hinj hgap
  obtain ⟨A⟩ := three_gap_certificate N.first_pos.le N.first_le_second N.second_le_third N.total
  exact ⟨frame (N.g₀/2), frame_equilateral _, 15,
    ⟨changeAxes (ofGaps A N.aperture) N.place N.vertex N.maps⟩⟩

theorem H1_proved : OMA.R_arxiv_2011_07244_R1.H1 :=
  H1_of_capDissections (capDissections_of_threeAxis three_axis_dissections)

end BlaschkeLebesgue.CompleteH1

end

section

open Set Function Metric Filter MeasureTheory Topology

open scoped ContDiff NNReal RealInnerProductSpace

open OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

namespace BlaschkeLebesgue.ShapeVariation

structure Deformation where
  map : Plane ≃ₜ Plane
  inverseLip : ∃ C, LipschitzWith C map.symm
  regular : Set Plane
  isOpen_regular : IsOpen regular
  regular_ae : ∀ᵐ x : Plane, x ∈ regular
  image_regular_ae : ∀ᵐ y : Plane, y ∈ map '' regular
  smoothOn : ContDiffOn ℝ 1 map regular
  inverseSmoothOn : ContDiffOn ℝ 1 map.symm (map '' regular)

theorem local_compact_extension {w : Plane → ℝ} {G : Set Plane} (hG : IsOpen G)
    (hw : ContDiffOn ℝ 1 w G) {x : Plane} (hx : x ∈ G) :
    ∃ g : Plane → ℝ, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ w =ᶠ[𝓝 x] g := by
  obtain ⟨d,hd,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hG.mem_nhds hx)
  let bump : ContDiffBump x := ⟨d/2,d,half_pos hd,half_lt_self hd⟩
  let g := fun y => bump y * w y
  have hsupport : tsupport bump ⊆ G := by rw [bump.tsupport_eq]; exact hball
  refine ⟨g, contDiff_iff_contDiffAt.mpr (fun y => ?_), bump.hasCompactSupport.mul_right, ?_⟩
  · by_cases hy : y ∈ tsupport bump
    · exact bump.contDiffAt.mul ((hw y (hsupport hy)).contDiffAt (hG.mem_nhds (hsupport hy)))
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [isClosed_tsupport _ |>.isOpen_compl.mem_nhds hy] with z hz
      simp [g, image_eq_zero_of_notMem_tsupport hz]
  · filter_upwards [ball_mem_nhds x bump.rIn_pos] with z hz
    simp [g,bump.one_of_mem_closedBall (ball_subset_closedBall hz)]

namespace Deformation

noncomputable def jac (T : Deformation) (x : Plane) : ℝ := |(fderiv ℝ T.map x).det|

noncomputable def transportedQuotient (T : Deformation) (f : Plane → ℝ) (p : ℝ) : ℝ :=
  (∫ x, T.jac x * ‖(fderiv ℝ f x).comp (fderiv ℝ T.map.symm (T.map x))‖^p) /
    (∫ x, T.jac x * |f x|^p)

theorem change_variables (T : Deformation) (g : Plane → ℝ) :
    (∫ y, g y) = ∫ x, T.jac x * g (T.map x) := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume T.isOpen_regular.measurableSet
    (fun x hx => ((T.smoothOn x hx).contDiffAt (T.isOpen_regular.mem_nhds hx)).differentiableAt_one.hasFDerivAt.hasFDerivWithinAt)
    T.map.injective.injOn g
  simpa only [Measure.restrict_eq_self_of_ae_mem T.regular_ae,
    Measure.restrict_eq_self_of_ae_mem T.image_regular_ae, smul_eq_mul, jac] using h

theorem pullback_quotient (T : Deformation) (f : Plane → ℝ) (hf : ContDiff ℝ ∞ f) (p : ℝ) :
    (∫ y, ‖fderiv ℝ (f ∘ T.map.symm) y‖^p) / (∫ y, |(f ∘ T.map.symm) y|^p) =
      T.transportedQuotient f p := by
  rw [T.change_variables (fun y => ‖fderiv ℝ (f ∘ T.map.symm) y‖^p),
    T.change_variables (fun y => |(f ∘ T.map.symm) y|^p)]
  unfold transportedQuotient
  simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
  congr 1
  apply integral_congr_ae
  filter_upwards [T.regular_ae] with x hx
  have hy : T.map x ∈ T.map '' T.regular := mem_image_of_mem _ hx
  have hyopen := T.map.isOpenMap _ T.isOpen_regular
  have hInv := ((T.inverseSmoothOn _ hy).contDiffAt (hyopen.mem_nhds hy)).differentiableAt_one
  rw [fderiv_comp _ ((hf.differentiable (by simp)).differentiableAt) hInv,
    Homeomorph.symm_apply_apply]

theorem eigenvalue_le_transportedQuotient (T : Deformation) {K : Set Plane}
    (hK : IsCompact K) {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hne : f ≠ 0)
    (hs : tsupport f ⊆ interior K) {p : ℝ} (hp : 0 < p) :
    firstEigenvalue (T.map '' K) p ≤ T.transportedQuotient f p := by
  have hc := hK.of_isClosed_subset (isClosed_tsupport f) (hs.trans interior_subset)
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hf (by simp)
  obtain ⟨D,hD⟩ := T.inverseLip
  have hts : tsupport (f ∘ T.map.symm) = T.map '' tsupport f := by
    rw [tsupport_comp_eq_preimage, T.map.image_eq_preimage_symm]
  have hcs : HasCompactSupport (f ∘ T.map.symm) := by
    change IsCompact (tsupport _)
    rw [hts]
    exact hc.image T.map.continuous
  have hspace : tsupport (f ∘ T.map.symm) ⊆ interior (T.map '' K) := by
    rw [hts, ← T.map.image_interior]; exact image_mono hs
  have hnon : f ∘ T.map.symm ≠ 0 := by
    intro hz
    apply hne
    funext x
    simpa using congrFun hz (T.map x)
  have hreg : ContDiffOn ℝ 1 (f ∘ T.map.symm) (T.map '' T.regular) :=
    (hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp_contDiffOn T.inverseSmoothOn
  rw [← T.pullback_quotient f hf]
  apply TrialMollification.eigenvalue_le_piecewise_quotient (hC.comp hD) hcs hspace hnon _ hp
  filter_upwards [T.image_regular_ae] with y hy
  exact local_compact_extension (T.map.isOpenMap _ T.isOpen_regular) hreg hy

theorem measurable_jac (T : Deformation) : Measurable T.jac :=
  (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ (T.map : Plane → Plane))).abs

end Deformation

noncomputable def energyRate {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (p j dj : ℝ) (a da : V) : ℝ :=
  dj * ‖a‖^p + j*((fderiv ℝ (fun z : V => ‖z‖^p) a) da)

theorem energyRate_eq_stress {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p : ℝ} (hp : 1 < p) (j dj : ℝ) (a da : V) :
    energyRate p j dj a da = dj*‖a‖^p+j*(p*‖a‖^(p-2)*⟪a,da⟫) := by
  simp [energyRate, fderiv_norm_rpow a hp]

private theorem energyRate_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p C W j dj : ℝ} {a da : V} (hp : 1 < p)
    (hC : 0 ≤ C) (hW : 0 ≤ W) (hj : |j| ≤ C) (hdj : |dj| ≤ C)
    (ha : ‖a‖ ≤ C*W) (hda : ‖da‖ ≤ C*W) :
    ‖energyRate p j dj a da‖ ≤ (C*(1+p)*C^p)*W^p := by
  have hp0 : 0 ≤ p := by linarith
  have hp1 : 0 ≤ p-1 := by linarith
  have hCW := mul_nonneg hC hW
  have hD := (fderiv ℝ (fun z : V => ‖z‖^p) a).le_opNorm da
  rw [norm_fderiv_norm_id_rpow a hp] at hD
  have hD' : ‖(fderiv ℝ (fun z : V => ‖z‖^p) a) da‖ ≤ p*(C*W)^(p-1)*(C*W) :=
    hD.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) ha hp1) hp0)
      hda (norm_nonneg _) (mul_nonneg hp0 (Real.rpow_nonneg hCW _)))
  have hpow : (C*W)^(p-1)*(C*W) = (C*W)^p := by
    rw [← Real.rpow_add_one' hCW (by linarith : p-1+1 ≠ 0), sub_add_cancel]
  calc
    _ ≤ ‖dj*‖a‖^p‖ + ‖j*((fderiv ℝ (fun z : V => ‖z‖^p) a) da)‖ := norm_add_le _ _
    _ ≤ C*(C*W)^p + C*(p*(C*W)^(p-1)*(C*W)) := by
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg a) p)]
      exact add_le_add (mul_le_mul hdj (Real.rpow_le_rpow (norm_nonneg _) ha hp0)
        (Real.rpow_nonneg (norm_nonneg _) _) hC)
        (mul_le_mul hj hD' (abs_nonneg _) hC)
    _ = _ := by rw [mul_assoc p _ _,hpow,Real.mul_rpow hC hW]; ring

theorem material_energy_derivative {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {p C : ℝ} (hp : 1 < p) (hC : 0 ≤ C)
    (j dj : ℝ → Plane → ℝ) (a da : ℝ → Plane → V) (W : Plane → ℝ)
    (hW : ∀ᵐ x, 0 ≤ W x) (hInt : Integrable (fun x => W x^p))
    (hjm : ∀ t, Measurable (j t)) (ham : ∀ t, Measurable (a t))
    (hdjm : Measurable (dj 0)) (hdam : Measurable (da 0))
    (hreg : ∀ᵐ x, ∀ t ∈ ball (0:ℝ) 1,
      HasDerivAt (fun s => j s x) (dj t x) t ∧ HasDerivAt (fun s => a s x) (da t x) t ∧
      |j t x| ≤ C ∧ |dj t x| ≤ C ∧ ‖a t x‖ ≤ C*W x ∧ ‖da t x‖ ≤ C*W x) :
    HasDerivAt (fun t => ∫ x, j t x*‖a t x‖^p)
      (∫ x, dj 0 x*‖a 0 x‖^p + j 0 x*(p*‖a 0 x‖^(p-2)*⟪a 0 x,da 0 x⟫)) 0 := by
  have hmeas (t : ℝ) : Measurable (fun x => j t x*‖a t x‖^p) :=
    (hjm t).mul ((ham t).norm.pow_const p)
  have hi : Integrable (fun x => j 0 x*‖a 0 x‖^p) := (hInt.const_mul (C*C^p)).mono'
    (hmeas _).aestronglyMeasurable (by
      filter_upwards [hreg,hW] with x hx hpos
      obtain ⟨_,_,hj,_,ha,_⟩ := hx 0 (mem_ball_self (by norm_num))
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have hh := mul_le_mul hj (Real.rpow_le_rpow (norm_nonneg _) ha (by linarith : 0 ≤ p))
        (Real.rpow_nonneg (norm_nonneg _) _) hC
      rw [Real.mul_rpow hC hpos, ←mul_assoc] at hh
      exact hh)
  have hRate : AEStronglyMeasurable (fun x => energyRate p (j 0 x) (dj 0 x) (a 0 x) (da 0 x)) volume := by
    simp only [energyRate_eq_stress hp]
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<1))
    (Eventually.of_forall fun t => (hmeas t).aestronglyMeasurable) hi hRate
    (bound := fun x => (C*(1+p)*C^p)*W x^p)
    (F' := fun t x => energyRate p (j t x) (dj t x) (a t x) (da t x)) ?_
    (hInt.const_mul _) ?_
  · simpa only [energyRate_eq_stress hp] using h.2
  · filter_upwards [hreg,hW] with x hx hpos
    intro t ht
    obtain ⟨_,_,hj,hdj,ha,hda⟩ := hx t ht
    exact energyRate_bound hp hC hpos hj hdj ha hda
  · filter_upwards [hreg] with x hx
    intro t ht
    obtain ⟨hj,ha,_⟩ := hx t ht
    have hh := ((hasFDerivAt_norm_rpow (a t x) hp).comp_hasDerivAt t ha)
    simpa only [energyRate, fderiv_norm_rpow _ hp, Function.comp_def, mul_comm (j t x)] using hj.fun_mul hh

theorem material_mass_derivative {C : ℝ} (j dj : ℝ → Plane → ℝ) (m : Plane → ℝ)
    (hm : Integrable m) (hm0 : ∀ᵐ x, 0 ≤ m x) (hjm : ∀ t, Measurable (j t))
    (hdjm : Measurable (dj 0)) (hj0 : ∀ᵐ x, j 0 x = 1)
    (hreg : ∀ᵐ x, ∀ t ∈ ball (0:ℝ) 1, HasDerivAt (fun s => j s x) (dj t x) t ∧ |dj t x| ≤ C) :
    HasDerivAt (fun t => ∫ x, j t x*m x) (∫ x, dj 0 x*m x) 0 := by
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<1))
    (Eventually.of_forall fun t => (hjm t).aestronglyMeasurable.mul hm.aestronglyMeasurable)
    (hm.congr (hj0.mono fun x hx => by simp [hx])) (hdjm.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    (F' := fun t x => dj t x*m x) (bound := fun x => C*m x) ?_ (hm.const_mul C) ?_).2
  · filter_upwards [hm0,hreg] with x hx hr
    intro t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx]
    exact mul_le_mul_of_nonneg_right (hr t ht).2 hx
  · filter_upwards [hreg] with x hr
    intro t ht
    exact (hr t ht).1.mul_const _

theorem normalized_stress_derivative {p C E : ℝ} (hp : 1 < p) (hC : 0 ≤ C)
    (j dj : ℝ → Plane → ℝ) (a da : ℝ → Plane → Plane) (W m : Plane → ℝ)
    (hW : ∀ᵐ x, 0 ≤ W x) (hInt : Integrable (fun x => W x^p))
    (hm : Integrable m) (hm0 : ∀ᵐ x, 0 ≤ m x) (hnorm : ∫ x, m x = 1)
    (hj0 : ∀ᵐ x, j 0 x=1) (hE : (∫ x, ‖a 0 x‖^p) = E)
    (hjm : ∀ t, Measurable (j t)) (ham : ∀ t, Measurable (a t))
    (hdjm : Measurable (dj 0)) (hdam : Measurable (da 0))
    (hreg : ∀ᵐ x, ∀ t ∈ ball (0:ℝ) 1,
      HasDerivAt (fun s => j s x) (dj t x) t ∧ HasDerivAt (fun s => a s x) (da t x) t ∧
      |j t x| ≤ C ∧ |dj t x| ≤ C ∧ ‖a t x‖ ≤ C*W x ∧ ‖da t x‖ ≤ C*W x) :
    HasDerivAt (fun t => (∫ x, j t x*‖a t x‖^p)/(∫ x, j t x*m x))
      ((∫ x, dj 0 x*‖a 0 x‖^p+p*‖a 0 x‖^(p-2)*⟪a 0 x,da 0 x⟫) -
       E*(∫ x, dj 0 x*m x)) 0 := by
  have he := material_energy_derivative hp hC j dj a da W hW hInt hjm ham hdjm hdam hreg
  have hd := material_mass_derivative j dj m hm hm0 hjm hdjm hj0
    (hreg.mono fun x hx t ht => ⟨(hx t ht).1,(hx t ht).2.2.2.1⟩)
  have h0 (g : Plane → ℝ) : (∫ x, j 0 x*g x) = ∫ x, g x :=
    integral_congr_ae (hj0.mono fun x hx => by simp only [hx,one_mul])
  have h1 := (h0 m).trans hnorm
  have h2 := (h0 (fun x => ‖a 0 x‖^p)).trans hE
  have hr := he.fun_div hd (by change (∫ x, j 0 x*m x) ≠ 0; rw [h1]; norm_num)
  have hrate : (∫ x, dj 0 x*‖a 0 x‖^p+j 0 x*(p*‖a 0 x‖^(p-2)*⟪a 0 x,da 0 x⟫)) =
      ∫ x, dj 0 x*‖a 0 x‖^p+p*‖a 0 x‖^(p-2)*⟪a 0 x,da 0 x⟫ :=
    integral_congr_ae (hj0.mono fun x hx => by simp only [hx,one_mul])
  simpa only [hrate,h1,h2,mul_one,one_pow,div_one] using hr

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Filter Function Metric MeasureTheory Topology

open scoped ENNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

namespace BlaschkeLebesgue.ShapeVariation

theorem integral_power_of_lp_approx {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {p C : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C) (v : ℕ → Plane → E) (u : Plane → E)
    (w : ℕ → Plane → F) (g : Plane → F) (hv : ∀ n, MemLp (v n) (ENNReal.ofReal p) volume)
    (hu : MemLp u (ENNReal.ofReal p) volume) (hwm : ∀ n, AEStronglyMeasurable (w n) volume)
    (hgm : AEStronglyMeasurable g volume)
    (hb : ∀ n, ∀ᵐ x, ‖w n x‖ ≤ C*‖v n x‖)
    (hg : ∀ᵐ x, ‖g x‖ ≤ C*‖u x‖)
    (hbg : ∀ n, ∀ᵐ x, ‖w n x-g x‖ ≤ C*‖v n x-u x‖)
    (hlim : Tendsto (fun n => lpNorm (v n-u) (ENNReal.ofReal p) volume) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖w n x‖^p) atTop (𝓝 (∫ x, ‖g x‖^p)) := by
  let q := ENNReal.ofReal p
  have hp0 : 0 < p := by linarith
  have hq : 1 ≤ q := by simpa [q] using (ENNReal.ofReal_le_ofReal hp)
  have hw (n) : MemLp (w n) q volume := (hv n).of_le_mul (hwm n) (hb n)
  have hgm' : MemLp g q volume := hu.of_le_mul hgm hg
  have hdiff (n : ℕ) : lpNorm (w n-g) q volume ≤ C*lpNorm (v n-u) q volume := by
    have hi := (hv n).sub hu
    have ho := (hw n).sub hgm'
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hi.eLpNorm_ne_top)
      (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := w n-g) (g := v n-u) (hbg n) q)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
      toReal_eLpNorm hi.aestronglyMeasurable, toReal_eLpNorm ho.aestronglyMeasurable] using h
  have hdlim : Tendsto (fun n => lpNorm (w n-g) q volume) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => lpNorm_nonneg) hdiff
    simpa using hlim.const_mul C
  have hnorms : Tendsto (fun n => lpNorm (w n) q volume) atTop (𝓝 (lpNorm g q volume)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) _ hdlim
    intro n
    rw [Real.norm_eq_abs,abs_le]
    constructor
    · linarith [lpNorm_le_lpNorm_add_lpNorm_sub (f := g) (hw n) hq]
    · linarith [lpNorm_le_lpNorm_add_lpNorm_sub' (f := w n) hgm' hq]
  have hint (a : Plane → F) (ha : AEStronglyMeasurable a volume) :
      (lpNorm a q volume)^p = ∫ x, ‖a x‖^p := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by simp [q,hp0]) (by simp [q]) ha]
    simp only [q, ENNReal.toReal_ofReal hp0.le, ← Real.rpow_mul (integral_nonneg fun x =>
      Real.rpow_nonneg (norm_nonneg (a x)) p), inv_mul_cancel₀ hp0.ne', Real.rpow_one]
  simpa only [hint _ (hwm _),hint _ hgm] using hnorms.rpow_const (p := p) (Or.inr hp0.le)

theorem weighted_power_approx {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {p M L : ℝ} (hp : 1 ≤ p) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (J : Plane → ℝ) (hJm : Measurable J) (hJ0 : ∀ x, 0 ≤ J x) (hJ : ∀ᵐ x, J x ≤ M)
    (A : Plane → E → F) (hA : ∀ᵐ x, ∀ z, ‖A x z‖ ≤ L*‖z‖)
    (hAsub : ∀ x v w, A x v - A x w = A x (v-w))
    (f : ℕ → Plane → E) (g : Plane → E)
    (hf : ∀ n, MemLp (f n) (ENNReal.ofReal p) volume) (hg : MemLp g (ENNReal.ofReal p) volume)
    (hfA : ∀ n, AEStronglyMeasurable (fun x => A x (f n x)) volume)
    (hgA : AEStronglyMeasurable (fun x => A x (g x)) volume)
    (hlim : Tendsto (fun n => lpNorm (f n-g) (ENNReal.ofReal p) volume) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, J x*‖A x (f n x)‖^p) atTop (𝓝 (∫ x, J x*‖A x (g x)‖^p)) := by
  have hp0 : 0 < p := by linarith
  let w (x : Plane) := (J x)^p⁻¹
  have hwm : Measurable w := hJm.pow_const _
  have hw0 (x) : 0 ≤ w x := Real.rpow_nonneg (hJ0 x) _
  have hwb : ∀ᵐ x, w x ≤ M^p⁻¹ :=
    hJ.mono fun x hx => Real.rpow_le_rpow (hJ0 x) hx (inv_nonneg.mpr hp0.le)
  have hpow (x) (v : E) : ‖w x*‖A x v‖‖^p = J x*‖A x v‖^p := by
    rw [Real.norm_of_nonneg (mul_nonneg (hw0 _) (norm_nonneg _)),
      Real.mul_rpow (hw0 _) (norm_nonneg _)]
    simp only [w, ← Real.rpow_mul (hJ0 x), inv_mul_cancel₀ hp0.ne', Real.rpow_one]
  have hbound (x) (hw : w x ≤ M^p⁻¹) (h : ∀ z, ‖A x z‖ ≤ L*‖z‖) (z) :
      w x*‖A x z‖ ≤ (M^p⁻¹*L)*‖z‖ := by
    rw [mul_assoc]
    exact mul_le_mul hw (h z) (norm_nonneg _) (Real.rpow_nonneg hM _)
  have h := integral_power_of_lp_approx hp (mul_nonneg (Real.rpow_nonneg hM p⁻¹) hL)
    f g (fun n x => w x*‖A x (f n x)‖) (fun x => w x*‖A x (g x)‖) hf hg
    (fun n => hwm.aestronglyMeasurable.mul (hfA n).norm) (hwm.aestronglyMeasurable.mul hgA.norm)
    ?_ ?_ ?_ hlim
  · simpa only [hpow] using h
  · intro n
    filter_upwards [hwb,hA] with x hx hA'
    rw [Real.norm_of_nonneg (mul_nonneg (hw0 _) (norm_nonneg _))]
    exact hbound x hx hA' _
  · filter_upwards [hwb,hA] with x hx hA'
    rw [Real.norm_of_nonneg (mul_nonneg (hw0 _) (norm_nonneg _))]
    exact hbound x hx hA' _
  · intro n
    filter_upwards [hwb,hA] with x hx hA'
    rw [←mul_sub,norm_mul,Real.norm_of_nonneg (hw0 _),Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (hw0 x)).trans
    rw [hAsub]
    exact hbound x hx hA' _

def ZeroTraceTrial (K : Set Plane) (p : ℝ) (u : Plane → ℝ) (G : Plane → Plane →L[ℝ] ℝ) : Prop :=
  MemLp u (ENNReal.ofReal p) volume ∧ MemLp G (ENNReal.ofReal p) volume ∧
    ∃ f : ℕ → Plane → ℝ, (∀ n, ContDiff ℝ ∞ (f n) ∧ tsupport (f n) ⊆ interior K) ∧
      Tendsto (fun n => lpNorm (f n-u) (ENNReal.ofReal p) volume) atTop (𝓝 0) ∧
      Tendsto (fun n => lpNorm (fderiv ℝ (f n)-G) (ENNReal.ofReal p) volume) atTop (𝓝 0)

theorem Deformation.eigenvalue_le_sobolev_transport (T : Deformation) {K : Set Plane}
    (hK : IsCompact K) {p M L : ℝ} (hp : 1 ≤ p) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hjac : ∀ᵐ x : Plane, T.jac x ≤ M)
    (hinv : ∀ᵐ x : Plane, ‖fderiv ℝ T.map.symm (T.map x)‖ ≤ L)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (hmass : 0 < ∫ x, T.jac x*|u x|^p) :
    firstEigenvalue (T.map '' K) p ≤
      (∫ x, T.jac x*‖(G x).comp (fderiv ℝ T.map.symm (T.map x))‖^p)/(∫ x, T.jac x*|u x|^p) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨hu,hG,f,hf,hfl,hGl⟩ := hz
  have hc (n) : HasCompactSupport (f n) :=
    hK.of_isClosed_subset (isClosed_tsupport _) ((hf n).2.trans interior_subset)
  have hfm (n) : MemLp (f n) (ENNReal.ofReal p) volume :=
    (hf n).1.continuous.memLp_of_hasCompactSupport (hc n)
  have hGm (n) : MemLp (fderiv ℝ (f n)) (ENNReal.ofReal p) volume :=
    ((hf n).1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport ((hc n).fderiv ℝ)
  have hd := weighted_power_approx hp hM zero_le_one T.jac T.measurable_jac (fun _ => abs_nonneg _) hjac
    (fun _ (t : ℝ) => t) (Eventually.of_forall fun _ _ => by simp) (fun _ _ _ => rfl)
    f u hfm hu (fun n => (hfm n).aestronglyMeasurable) hu.aestronglyMeasurable hfl
  simp only [Real.norm_eq_abs] at hd
  let B (x : Plane) := fderiv ℝ T.map.symm (T.map x)
  have hBm : Measurable B := (measurable_fderiv ℝ (T.map.symm : Plane → Plane)).comp T.map.continuous.measurable
  have hmeas (F : Plane → Plane →L[ℝ] ℝ) (h : AEStronglyMeasurable F volume) :
      AEStronglyMeasurable (fun x => (F x).comp (B x)) volume :=
    (continuous_fst.clm_comp continuous_snd).comp_aestronglyMeasurable
      (h.prodMk hBm.aestronglyMeasurable)
  have hn := weighted_power_approx hp hM hL T.jac T.measurable_jac (fun _ => abs_nonneg _) hjac
    (fun x (v : Plane →L[ℝ] ℝ) => v.comp (B x)) (hinv.mono fun x hx v =>
      (v.opNorm_comp_le _).trans (by rw [mul_comm L]; exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)))
    (fun _ _ _ => rfl) (fun n => fderiv ℝ (f n)) G hGm hG
    (fun n => hmeas _ (hGm n).aestronglyMeasurable) (hmeas _ hG.aestronglyMeasurable) hGl
  apply ge_of_tendsto (hn.div hd hmass.ne')
  filter_upwards [hd.eventually_const_lt hmass] with n hpos
  have hne : f n ≠ 0 := by
    intro he
    simp [he,Real.zero_rpow hp0.ne'] at hpos
  exact T.eigenvalue_le_transportedQuotient hK (hf n).1 hne (hf n).2 hp0

noncomputable def Deformation.materialGradient (T : Deformation) (G : Plane → Plane →L[ℝ] ℝ)
    (x : Plane) : Plane := (InnerProductSpace.toDual ℝ Plane).symm
      ((G x).comp (fderiv ℝ T.map.symm (T.map x)))

theorem Deformation.norm_materialGradient (T : Deformation) (G : Plane → Plane →L[ℝ] ℝ) (x : Plane) :
    ‖T.materialGradient G x‖ = ‖(G x).comp (fderiv ℝ T.map.symm (T.map x))‖ :=
  (InnerProductSpace.toDual ℝ Plane).symm.norm_map _

def SpectralUpperTest (K : Set Plane) (p : ℝ) (T : ℝ → Deformation) (s : ℝ) : Prop :=
  ∃ q : ℝ → ℝ, q 0=firstEigenvalue K p ∧ HasDerivAt q s 0 ∧
    ∀ᶠ t in 𝓝 (0:ℝ), firstEigenvalue ((T t).map '' K) p ≤ q t

theorem SpectralUpperTest.right_slope {K : Set Plane} {p s : ℝ} {T : ℝ → Deformation}
    (h : SpectralUpperTest K p T s) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (firstEigenvalue ((T t).map '' K) p-firstEigenvalue K p)/t < s+ε := by
  obtain ⟨q,h0,hder,hq⟩ := h
  have hs : Tendsto (slope q 0) (𝓝[>] (0:ℝ)) (𝓝 s) :=
    (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0:ℝ))
      (show (0:ℝ) ∉ Ioi 0 from fun h => (lt_irrefl (0:ℝ)) h)).1 hder.hasDerivWithinAt
  filter_upwards [hs.eventually_lt_const (show s<s+ε by linarith),
    hq.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hqt hpos
  rw [slope_def_field,sub_zero,h0] at ht
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (sub_le_sub_right hqt _) hpos.le) ht

theorem spectral_ground_state_upper_test {K : Set Plane} (hK : IsCompact K) {p C : ℝ}
    (hp : 1 < p) (hC : 0 ≤ C) (T : ℝ → Deformation) (hId : (T 0).map=Homeomorph.refl Plane)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (hGm : Measurable G) (hmass : (∫ x, |u x|^p)=1)
    (henergy : (∫ x, ‖G x‖^p)=firstEigenvalue K p)
    (dj : ℝ → Plane → ℝ) (da : ℝ → Plane → Plane)
    (hdj : Measurable (dj 0)) (hda : Measurable (da 0))
    (hreg : ∀ᵐ x, ∀ t ∈ ball (0:ℝ) 1,
      HasDerivAt (fun s => (T s).jac x) (dj t x) t ∧
      HasDerivAt (fun s => (T s).materialGradient G x) (da t x) t ∧
      |(T t).jac x| ≤ C ∧ |dj t x| ≤ C ∧ ‖(T t).materialGradient G x‖ ≤ C*‖G x‖ ∧
      ‖da t x‖ ≤ C*‖G x‖) :
    let slopeBound := (∫ x, dj 0 x*‖G x‖^p+
      p*‖G x‖^(p-2)*⟪(InnerProductSpace.toDual ℝ Plane).symm (G x), da 0 x⟫) -
      firstEigenvalue K p*(∫ x, dj 0 x*|u x|^p)
    SpectralUpperTest K p T slopeBound := by
  let m (x : Plane) := |u x|^p
  let a (t : ℝ) (x : Plane) := (T t).materialGradient G x
  let j (t : ℝ) (x : Plane) := (T t).jac x
  let N (t : ℝ) := ∫ x, j t x*‖a t x‖^p
  let D (t : ℝ) := ∫ x, j t x*m x
  let s := (∫ x, dj 0 x*‖G x‖^p+p*‖G x‖^(p-2)*⟪(InnerProductSpace.toDual ℝ Plane).symm (G x),da 0 x⟫) -
    firstEigenvalue K p*(∫ x, dj 0 x*m x)
  have hp0 := zero_lt_one.trans hp
  have hj0 (x) : j 0 x=1 := by simp [j, Deformation.jac,hId,ContinuousLinearMap.det]
  have ha0 (x) : a 0 x=(InnerProductSpace.toDual ℝ Plane).symm (G x) := by
    simp [a, Deformation.materialGradient,hId]
  have ha0norm (x) : ‖a 0 x‖=‖G x‖ := by rw [ha0]; exact (InnerProductSpace.toDual ℝ Plane).symm.norm_map _
  have hm : Integrable m := by
    simpa [m, ENNReal.toReal_ofReal hp0.le,Real.norm_eq_abs] using
      hz.1.integrable_norm_rpow (by simp [hp0]) (by simp)
  have hWi : Integrable (fun x => ‖G x‖^p) := by
    simpa [ENNReal.toReal_ofReal hp0.le] using hz.2.1.integrable_norm_rpow (by simp [hp0]) (by simp)
  have hm0 (x) : 0 ≤ m x := Real.rpow_nonneg (abs_nonneg _) _
  have ham (t) : Measurable (a t) := by
    have hB := (measurable_fderiv ℝ ((T t).map.symm : Plane → Plane)).comp (T t).map.continuous.measurable
    exact (InnerProductSpace.toDual ℝ Plane).symm.continuous.measurable.comp
      ((continuous_fst.clm_comp continuous_snd).measurable.comp (hGm.prodMk hB))
  have hD0 : D 0=1 := by simpa only [D,hj0,one_mul] using hmass
  have hN0 : N 0=firstEigenvalue K p := by simpa only [N,hj0,one_mul,ha0norm] using henergy
  have hD := material_mass_derivative j dj m hm (Eventually.of_forall hm0)
    (fun t => (T t).measurable_jac) hdj (Eventually.of_forall hj0)
    (hreg.mono fun x hx t ht => ⟨(hx t ht).1,(hx t ht).2.2.2.1⟩)
  have hDpos : ∀ᶠ t in 𝓝 (0:ℝ), 0 < D t :=
    hD.continuousAt.eventually_const_lt (show 0 < D 0 by rw [hD0]; norm_num)
  have hQ' := normalized_stress_derivative hp hC j dj a da (fun x => ‖G x‖) m
    (Eventually.of_forall fun x => norm_nonneg _) hWi hm (Eventually.of_forall hm0) hmass
    (Eventually.of_forall hj0) (by simpa only [ha0norm] using henergy)
    (fun t => (T t).measurable_jac) ham hdj hda hreg
  have hQ : HasDerivAt (fun t => N t/D t) s 0 := by
    simpa only [s,N,D,ha0, LinearIsometryEquiv.norm_map] using hQ'
  refine ⟨fun t => N t/D t, by simp only [hN0,hD0,div_one],hQ,?_⟩
  filter_upwards [hDpos, ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<1)] with t hmassT ht1
  obtain ⟨L,hL⟩ := (T t).inverseLip
  have hupper := (T t).eigenvalue_le_sobolev_transport hK hp.le hC L.coe_nonneg
    (hreg.mono fun x hx => (le_abs_self _).trans (hx t ht1).2.2.1)
    (Eventually.of_forall fun x => norm_fderiv_le_of_lipschitz ℝ hL) hz hmassT
  have hN (z) : N z = ∫ x, (T z).jac x*‖(G x).comp (fderiv ℝ (T z).map.symm ((T z).map x))‖^p := by
    simp only [N,j,a,Deformation.norm_materialGradient]
  rw [← hN] at hupper
  exact hupper

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Metric Filter MeasureTheory Topology

open scoped RealInnerProductSpace

open OMA.S_arxiv_2011_07244

namespace BlaschkeLebesgue.ShapeVariation

noncomputable def Deformation.inverseSpatial (T : Deformation) (x : Plane) : Plane →L[ℝ] Plane :=
  fderiv ℝ T.map.symm (T.map x)

noncomputable def materialVector (G : Plane →L[ℝ] ℝ) (A : Plane →L[ℝ] Plane) : Plane :=
  (InnerProductSpace.toDual ℝ Plane).symm (G.comp A)

theorem materialVector_bound (G : Plane →L[ℝ] ℝ) (A : Plane →L[ℝ] Plane) :
    ‖materialVector G A‖ ≤ ‖A‖*‖G‖ := by
  rw [materialVector,LinearIsometryEquiv.norm_map,mul_comm]
  exact G.opNorm_comp_le A

theorem materialVector_time_derivative (G : Plane →L[ℝ] ℝ) (B : ℝ → Plane →L[ℝ] Plane)
    {t : ℝ} {D : Plane →L[ℝ] Plane} (ht : HasDerivAt B D t) :
    HasDerivAt (fun s => materialVector G (B s)) (materialVector G D) t := by
  let M := ((InnerProductSpace.toDual ℝ Plane).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℝ Plane Plane ℝ) G)
  exact M.hasFDerivAt.comp_hasDerivAt t ht

theorem upper_test_of_coefficient_rates {K : Set Plane} (hK : IsCompact K) {p C : ℝ}
    (hp : 1 < p) (hC : 0 ≤ C) (T : ℝ → Deformation) (hId : (T 0).map=Homeomorph.refl Plane)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (hGm : Measurable G) (hmass : (∫ x, |u x|^p)=1)
    (henergy : (∫ x, ‖G x‖^p)=firstEigenvalue K p)
    (dj : ℝ → Plane → ℝ) (dB : ℝ → Plane → Plane →L[ℝ] Plane)
    (hdj : Measurable (dj 0)) (hdB : Measurable (dB 0))
    (hreg : ∀ᵐ x, ∀ t ∈ ball (0:ℝ) 1,
      HasDerivAt (fun s => (T s).jac x) (dj t x) t ∧
      HasDerivAt (fun s => (T s).inverseSpatial x) (dB t x) t ∧
      |(T t).jac x| ≤ C ∧ |dj t x| ≤ C ∧ ‖(T t).inverseSpatial x‖ ≤ C ∧ ‖dB t x‖ ≤ C) :
    SpectralUpperTest K p T ((∫ x, dj 0 x*‖G x‖^p +
      p*‖G x‖^(p-2)*⟪(InnerProductSpace.toDual ℝ Plane).symm (G x),materialVector (G x) (dB 0 x)⟫) -
      firstEigenvalue K p*(∫ x, dj 0 x*|u x|^p)) := by
  apply spectral_ground_state_upper_test hK hp hC T hId hz hGm hmass henergy dj
    (fun t x => materialVector (G x) (dB t x)) hdj
  · exact (InnerProductSpace.toDual ℝ Plane).symm.continuous.measurable.comp
      ((continuous_fst.clm_comp continuous_snd).measurable.comp (hGm.prodMk hdB))
  · filter_upwards [hreg] with x hx
    intro t ht
    obtain ⟨hd,ha,hj,hj',hB,hB'⟩ := hx t ht
    exact ⟨hd,materialVector_time_derivative _ _ ha,hj,hj',
      (materialVector_bound (G x) _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _)),
      (materialVector_bound (G x) _).trans (mul_le_mul_of_nonneg_right hB' (norm_nonneg _))⟩

end BlaschkeLebesgue.ShapeVariation

end

section

open MeasureTheory

open OMA.S_arxiv_2011_07244

open scoped RealInnerProductSpace

namespace BlaschkeLebesgue.ShapeVariation

noncomputable def signedEnergy (p lam : ℝ) (u : Plane → ℝ) (G : Plane → Plane →L[ℝ] ℝ) : ℝ :=
  (∫ x, ‖G x‖^p)-lam*(∫ x, |u x|^p)

noncomputable def Deformation.materialEnergy (T : Deformation) (p lam : ℝ) (u : Plane → ℝ)
    (G : Plane → Plane →L[ℝ] ℝ) : ℝ :=
  (∫ x, T.jac x*‖(G x).comp (T.inverseSpatial x)‖^p)-lam*(∫ x, T.jac x*|u x|^p)

noncomputable def stressWork (p lam : ℝ) (u : Plane → ℝ) (G : Plane → Plane →L[ℝ] ℝ)
    (D : Plane → Plane →L[ℝ] Plane) : ℝ :=
  (∫ x, LinearMap.trace ℝ Plane (D x).toLinearMap*‖G x‖^p
    -p*‖G x‖^(p-2)*(G x (D x ((InnerProductSpace.toDual ℝ Plane).symm (G x))))) -
    lam*(∫ x, LinearMap.trace ℝ Plane (D x).toLinearMap*|u x|^p)

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Metric MeasureTheory Filter

open scoped Topology

namespace BlaschkeLebesgue.GroundStateConvexity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]

noncomputable def deficit (p : ℝ) (u v : E) : ℝ :=
  (‖u‖^p+‖v‖^p)/2-‖(1/2:ℝ) • (u+v)‖^p

theorem deficit_pos {p : ℝ} (hp : 1 < p) {u v : E} (hne : u ≠ v) : 0 < deficit p u v := by
  have hp0 : 0 < p := by linarith
  unfold deficit
  apply sub_pos.mpr
  by_cases he : ‖u‖=‖v‖
  · have hm := Real.rpow_lt_rpow (norm_nonneg _) ((norm_midpoint_lt_iff he).mpr hne) hp0
    rw [← he]
    linarith
  · have hs := (strictConvexOn_rpow hp).2 (norm_nonneg u) (norm_nonneg v) he
      (by norm_num : 0 < (1/2:ℝ)) (by norm_num : 0 < (1/2:ℝ)) (by norm_num)
    simp only [smul_eq_mul] at hs
    apply lt_of_le_of_lt _ (show ((1/2:ℝ)*‖u‖+(1/2:ℝ)*‖v‖)^p < (‖u‖^p+‖v‖^p)/2 by linarith)
    apply Real.rpow_le_rpow (norm_nonneg _) _ hp0.le
    rw [norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith [norm_add_le u v]

theorem deficit_nonneg {p : ℝ} (hp : 1 < p) (u v : E) : 0 ≤ deficit p u v := by
  by_cases he : u=v
  · subst v
    have e : (1/2:ℝ) • (u+u)=u := by module
    simp only [deficit,e]
    linarith
  exact (deficit_pos hp he).le

omit [StrictConvexSpace ℝ E] in
theorem deficit_smul {p r : ℝ} (hr : 0 ≤ r) (u v : E) :
    deficit p (r • u) (r • v) = r^p*deficit p u v := by
  simp only [deficit, ← smul_add, smul_comm (1/2:ℝ) r, norm_smul_of_nonneg hr,
    Real.mul_rpow hr (norm_nonneg _)]
  ring

theorem difference_control [ProperSpace E] {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : E,
      ‖u-v‖^p ≤ ε*(‖u‖^p+‖v‖^p) + C*deficit p u v := by
  have hp0 : 0 < p := by linarith
  let S := {z : E × E | z.1 ∈ closedBall 0 1 ∧ z.2 ∈ closedBall 0 1 ∧ ε ≤ ‖z.1-z.2‖^p}
  have sc : IsCompact S := by
    have hc := (isCompact_closedBall (0:E) 1).prod (isCompact_closedBall (0:E) 1)
    have hcl : IsClosed {z : E × E | ε ≤ ‖z.1-z.2‖^p} := isClosed_le continuous_const
      ((continuous_fst.sub continuous_snd).norm.rpow_const fun _ => Or.inr hp0.le)
    exact (hc.inter_right hcl).of_isClosed_subset
      (isClosed_closedBall.preimage continuous_fst |>.inter
       ((isClosed_closedBall.preimage continuous_snd).inter hcl)) (by intro x hx; exact ⟨⟨hx.1,hx.2.1⟩,hx.2.2⟩)
  have hunit : ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : E, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      ‖u-v‖^p ≤ ε + C*deficit p u v := by
    by_cases hne : S.Nonempty
    · have hdcont : Continuous (fun z : E × E => deficit p z.1 z.2) := by
        unfold deficit
        fun_prop (disch := first | exact hp0.le | exact Or.inr hp0.le)
      obtain ⟨z,hz,hm⟩ := sc.exists_isMinOn hne hdcont.continuousOn
      have hn : z.1 ≠ z.2 := by
        intro he
        have hb := hz.2.2
        simp [he,Real.zero_rpow hp0.ne'] at hb
        linarith
      let d := deficit p z.1 z.2
      have hd : 0 < d := deficit_pos hp hn
      let C := (2:ℝ)^p/d
      have hC : 0 ≤ C := by dsimp [C]; positivity
      refine ⟨C,hC,fun u v hu hv => ?_⟩
      by_cases h : ε ≤ ‖u-v‖^p
      · have hmem : (u,v) ∈ S := ⟨by simpa using hu,by simpa using hv,h⟩
        have hmin : d ≤ deficit p u v := hm hmem
        have hdist : ‖u-v‖^p ≤ (2:ℝ)^p := Real.rpow_le_rpow (norm_nonneg _) (by
          linarith [norm_sub_le u v]) hp0.le
        have hprod := mul_le_mul_of_nonneg_left hmin hC
        have he : C*d=(2:ℝ)^p := div_mul_cancel₀ _ hd.ne'
        linarith
      · linarith [mul_nonneg hC (deficit_nonneg hp u v)]
    · refine ⟨0,le_rfl,fun u v hu hv => ?_⟩
      simp only [zero_mul,add_zero]
      by_contra! h
      exact hne ⟨(u,v),by simpa using hu,by simpa using hv,h.le⟩
  obtain ⟨C,hC,huv⟩ := hunit
  refine ⟨C,hC,fun u v => ?_⟩
  let R := max ‖u‖ ‖v‖
  have hu : ‖u‖ ≤ R := le_max_left _ _
  have hv : ‖v‖ ≤ R := le_max_right _ _
  have hRn : 0 ≤ R := (norm_nonneg _).trans hu
  by_cases hR : R=0
  · have uh : u=0 := norm_eq_zero.mp (by linarith [norm_nonneg u])
    have vh : v=0 := norm_eq_zero.mp (by linarith [norm_nonneg v])
    simp [uh,vh,deficit,Real.zero_rpow hp0.ne']
  have hr : 0 < R := lt_of_le_of_ne hRn (Ne.symm hR)
  have hscale (x : E) (hx : ‖x‖ ≤ R) : ‖R⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hRn), ← div_eq_inv_mul, div_le_one hr]
    exact hx
  have hn := huv (R⁻¹ • u) (R⁻¹ • v) (hscale u hu) (hscale v hv)
  have hn' := mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg hRn p)
  rw [← smul_sub,norm_smul_of_nonneg (inv_nonneg.mpr hRn),Real.mul_rpow (inv_nonneg.mpr hRn) (norm_nonneg _),
    deficit_smul (inv_nonneg.mpr hRn),Real.inv_rpow hRn] at hn'
  have hcancel : R^p*(R^p)⁻¹=1 := mul_inv_cancel₀ (Real.rpow_pos_of_pos hr p).ne'
  have hsum : R^p ≤ ‖u‖^p+‖v‖^p := by
    rcases le_total ‖u‖ ‖v‖ with h | h
    · simp only [R,max_eq_right h]; linarith [Real.rpow_nonneg (norm_nonneg u) p]
    · simp only [R,max_eq_left h]; linarith [Real.rpow_nonneg (norm_nonneg v) p]
  calc
    _ = R^p*((R^p)⁻¹*‖u-v‖^p) := by rw [← mul_assoc,hcancel,one_mul]
    _ ≤ R^p*(ε+C*((R^p)⁻¹*deficit p u v)) := hn'
    _ = ε*R^p+C*deficit p u v := by
      linear_combination C*deficit p u v*hcancel
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hsum hε.le]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

noncomputable def energy (p : ℝ) (μ : Measure X) (u : X → E) : ℝ :=
  ∫ x, ‖u x‖^p ∂μ

omit [StrictConvexSpace ℝ E] [NormedSpace ℝ E] in
theorem energy_integrable {p : ℝ} (hp : 0 < p) {f : X → E}
    (hf : MemLp f (ENNReal.ofReal p) μ) : Integrable (fun x => ‖f x‖^p) μ := by
  simpa only [ENNReal.toReal_ofReal hp.le] using hf.integrable_norm_rpow
    (by simp [hp]) (by simp)

omit [StrictConvexSpace ℝ E] [NormedSpace ℝ E] in
theorem lpNorm_power {p : ℝ} (hp : 0 < p) {f : X → E}
    (hf : AEStronglyMeasurable f μ) : lpNorm f (ENNReal.ofReal p) μ ^ p = energy p μ f := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp [hp]) (by simp) hf,
    ENNReal.toReal_ofReal hp.le, ← Real.rpow_mul (integral_nonneg fun x =>
    Real.rpow_nonneg (norm_nonneg (f x)) p), inv_mul_cancel₀ hp.ne',Real.rpow_one,energy]

theorem integrated_difference_control [ProperSpace E] {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f g : X → E, MemLp f (ENNReal.ofReal p) μ →
    MemLp g (ENNReal.ofReal p) μ →
    energy p μ (f-g) ≤ ε*(energy p μ f+energy p μ g) +
      C*((energy p μ f+energy p μ g)/2-energy p μ ((1/2:ℝ) • (f+g))) := by
  obtain ⟨C,hC,h⟩ := difference_control (E := E) hp hε
  refine ⟨C,hC,fun f g hf hg => ?_⟩
  have hp0 : 0 < p := by linarith
  have fi := energy_integrable hp0 hf
  have gi := energy_integrable hp0 hg
  have mi := energy_integrable hp0 ((hf.add hg).const_smul (1/2:ℝ))
  let F (x : X) := ‖f x‖^p + ‖g x‖^p
  let M (x : X) := ‖(1/2:ℝ) • (f x+g x)‖^p
  have hiF : Integrable F μ := fi.add gi
  have hiM : Integrable M μ := mi
  have hd : Integrable (fun x => F x/2-M x) μ := (hiF.div_const _).sub hiM
  have hi := integral_mono (energy_integrable hp0 (hf.sub hg))
    ((hiF.const_mul ε).add (hd.const_mul C)) (fun x => h (f x) (g x))
  change energy p μ (f-g) ≤ ∫ x, ε*F x+C*(F x/2-M x) ∂μ at hi
  rw [integral_add (hiF.const_mul _) (hd.const_mul _),integral_const_mul,integral_const_mul,
    integral_sub (hiF.div_const _) hiM,integral_div] at hi
  have hF : (∫ x, F x ∂μ) = energy p μ f+energy p μ g := integral_add fi gi
  rwa [hF] at hi

theorem gradients_cauchy [ProperSpace E] {p B : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (G : ℕ → X → E) (hm : ∀ n, MemLp (G n) (ENNReal.ofReal p) μ)
    (hb : ∀ n, energy p μ (G n) ≤ B)
    (hgap : Tendsto (fun ij : ℕ × ℕ =>
      (energy p μ (G ij.1)+energy p μ (G ij.2))/2 -
      energy p μ ((1/2:ℝ) • (G ij.1+G ij.2))) atTop (𝓝 0)) :
    CauchySeq (fun n => (hm n).toLp (G n)) := by
  have hp0 : 0 < p := by linarith
  have hB : 0 ≤ B := le_trans (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) (hb 0)
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  let δ := ε^p/(4*(B+1))
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C,hC,hcontrol⟩ := integrated_difference_control (μ := μ) (E := E) hp hd
  have hlim := hgap.const_mul C
  simp only [mul_zero] at hlim
  have hev := hlim.eventually_lt_const (show (0:ℝ)< ε^p/2 by positivity)
  obtain ⟨ij,hij⟩ := eventually_atTop.mp hev
  refine ⟨max ij.1 ij.2, fun m hm' n hn' => ?_⟩
  have hmn := hij (m,n) ⟨(le_max_left ..).trans hm',(le_max_right ..).trans hn'⟩
  have hctrl := hcontrol (G m) (G n) (hm m) (hm n)
  have hδ : δ*(4*(B+1))=ε^p := div_mul_cancel₀ _ (by positivity)
  have heps : energy p μ (G m-G n) < ε^p := by
    dsimp at hmn
    nlinarith only [hctrl,hmn,hδ,hd,mul_le_mul_of_nonneg_left (add_le_add (hb m) (hb n)) hd.le]
  have hn := (Real.rpow_lt_rpow_iff (lpNorm_nonneg (f := G m-G n)) he.le hp0).mp
    ((lpNorm_power hp0 ((hm m).sub (hm n)).1).trans_lt heps)
  simpa only [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp,
    toReal_eLpNorm ((hm m).sub (hm n)).1] using hn

end BlaschkeLebesgue.GroundStateConvexity

end

section

open Set Metric Filter MeasureTheory

open scoped ContDiff Topology ENNReal

open OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.Caps BlaschkeLebesgue.GroundStateConvexity

namespace BlaschkeLebesgue.MinimizingTrials

theorem eigenvalue_mul_mass {K : Set Plane} (hK : IsCompact K) {f : Plane → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ interior K) {p : ℝ} (hp : 0 < p) :
    firstEigenvalue K p * energy p volume f ≤ energy p volume (fderiv ℝ f) := by
  by_cases hz : f = 0
  · simp [hz, energy, Real.zero_rpow hp.ne']
  have hmass := smoothRayleigh_den_pos hf (hK.of_isClosed_subset (isClosed_tsupport _) (hs.trans interior_subset)) hz hp
  have hl : firstEigenvalue K p ≤ energy p volume (fderiv ℝ f) / energy p volume f := by
    apply csInf_le
    · refine ⟨0,fun _ ⟨g,_,_,_,hq⟩ => ?_⟩
      rw [hq]
      exact div_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
        (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    · refine ⟨f,hz,hf,hs,?_⟩
      simp [energy,Real.norm_eq_abs]
  apply (le_div_iff₀ _).mp hl
  simpa [energy,Real.norm_eq_abs] using hmass

end BlaschkeLebesgue.MinimizingTrials

end

section

open Set Metric Filter MeasureTheory

open scoped ContDiff Topology ENNReal

open OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.GroundStateConvexity BlaschkeLebesgue.MinimizingTrials

open BlaschkeLebesgue.ShapeVariation

namespace BlaschkeLebesgue.GroundStateLimit

set_option maxHeartbeats 950000 in
private theorem dual_strict : StrictConvexSpace ℝ (Plane →L[ℝ] ℝ) := by
  let e := (InnerProductSpace.toDual ℝ Plane).symm
  apply StrictConvexSpace.of_norm_add_ne_two
  intro a b ha hb hab he
  have eqn : ‖e a‖ = ‖e b‖ := by simpa only [e.norm_map] using ha.trans hb.symm
  have h := (norm_midpoint_lt_iff eqn).mpr (fun h => hab (e.injective h))
  rw [norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),←map_add,e.norm_map,e.norm_map,ha,he] at h
  norm_num at h

set_option maxHeartbeats 950000 in
private theorem lp_power {E : Type} [NormedAddCommGroup E] {p : ℝ} (hp : 0 < p)
    {f : Plane → E} (hf : MemLp f (ENNReal.ofReal p) volume) :
    ‖hf.toLp f‖^p = energy p volume f := by
  rw [Lp.norm_toLp,toReal_eLpNorm hf.1,lpNorm_power hp hf.1]

set_option maxHeartbeats 950000 in
theorem lp_limit {E : Type} [NormedAddCommGroup E] {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {f : ℕ → Plane → E}
    (hf : ∀ n, MemLp (f n) (ENNReal.ofReal p) volume) {U : Lp E (ENNReal.ofReal p) volume}
    (ht : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 U)) :
    Tendsto (fun n => lpNorm (f n-(U : Plane → E)) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  have h := (ht.sub tendsto_const_nhds (b := U)).norm
  simp only [sub_self,norm_zero] at h
  apply h.congr
  intro n
  change ‖(hf n).toLp (f n)-U‖ = _
  calc
    _ = ‖(hf n).toLp (f n)-(Lp.memLp U).toLp (U : Plane → E)‖ := by rw [Lp.toLp_coeFn]
    _ = _ := by rw [←MemLp.toLp_sub,Lp.norm_toLp,toReal_eLpNorm ((hf n).sub (Lp.memLp U)).1]

set_option maxHeartbeats 950000 in
private theorem mid_mem {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : ℝ} (f g : Plane → V) (hf : MemLp f (ENNReal.ofReal p) volume)
    (hg : MemLp g (ENNReal.ofReal p) volume) :
    MemLp ((1/2:ℝ) • (f+g)) (ENNReal.ofReal p) volume :=
  (hf.add hg).const_smul (1/2:ℝ)

set_option maxHeartbeats 950000 in
theorem attained_with_gradient_limit {K : Set Plane} (hK : IsCompact K) {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (f : ℕ → Plane → ℝ)
    (hf : ∀ n, ContDiff ℝ ∞ (f n) ∧ tsupport (f n) ⊆ interior K ∧ energy p volume (f n) = 1)
    (he : Tendsto (fun n => energy p volume (fderiv ℝ (f n))) atTop (𝓝 (firstEigenvalue K p)))
    (hm : ∀ n, MemLp (f n) (ENNReal.ofReal p) volume)
    (U : Lp ℝ (ENNReal.ofReal p) volume) (hU : Tendsto (fun n => (hm n).toLp (f n)) atTop (𝓝 U)) :
    ∃ G : Lp (Plane →L[ℝ] ℝ) (ENNReal.ofReal p) volume,
      ZeroTraceTrial K p U G ∧ energy p volume (U : Plane → ℝ) = 1 ∧
      energy p volume (G : Plane → Plane →L[ℝ] ℝ) = firstEigenvalue K p ∧
      Tendsto (fun n => lpNorm (fderiv ℝ (f n)-(G : Plane → Plane →L[ℝ] ℝ)) (ENNReal.ofReal p) volume)
        atTop (𝓝 0) := by
  let _ := dual_strict
  have hp0 : 0 < p := by linarith
  let D (n : ℕ) : Plane → Plane →L[ℝ] ℝ := fderiv ℝ (f n)
  let m (i j : ℕ) : Plane → ℝ := (1/2:ℝ) • (f i + f j)
  let H (i j : ℕ) : Plane → Plane →L[ℝ] ℝ := (1/2:ℝ) • (D i + D j)
  have hcpt (n : ℕ) : HasCompactSupport (f n) :=
    hK.of_isClosed_subset (isClosed_tsupport _) ((hf n).2.1.trans interior_subset)
  have hDm (n : ℕ) : MemLp (D n) (ENNReal.ofReal p) volume :=
    ((hf n).1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
      ((hcpt n).fderiv ℝ)
  have hmm (i j : ℕ) : MemLp (m i j) (ENNReal.ofReal p) volume := mid_mem (f i) (f j) (hm i) (hm j)
  have hHm (i j : ℕ) : MemLp (H i j) (ENNReal.ofReal p) volume := mid_mem (V := Plane →L[ℝ] ℝ) (D i) (D j) (hDm i) (hDm j)
  have fstlim : Tendsto (@Prod.fst ℕ ℕ) atTop atTop := by
    rw [←prod_atTop_atTop_eq]; exact tendsto_fst
  have sndlim : Tendsto (@Prod.snd ℕ ℕ) atTop atTop := by
    rw [←prod_atTop_atTop_eq]; exact tendsto_snd
  have hmass : ‖U‖^p = 1 := by
    have h := (Real.continuous_rpow_const hp0.le).continuousAt.tendsto.comp hU.norm
    apply tendsto_nhds_unique h
    apply (tendsto_const_nhds (x := (1:ℝ))).congr
    intro n
    exact ((lp_power hp0 (hm n)).trans (hf n).2.2).symm
  have hmid : Tendsto (fun ij : ℕ × ℕ => energy p volume (m ij.1 ij.2)) atTop (𝓝 1) := by
    have hmidU : (1/2:ℝ) • (U+U) = U := by module
    have h := ((hU.comp fstlim).add (hU.comp sndlim)).const_smul (1/2:ℝ)
    rw [hmidU] at h
    have h' := (Real.continuous_rpow_const hp0.le).continuousAt.tendsto.comp h.norm
    convert h' using 1
    · funext ij
      change energy p volume (m ij.1 ij.2) = ‖(1/2:ℝ) • ((hm ij.1).toLp (f ij.1)+(hm ij.2).toLp (f ij.2))‖^p
      rw [←MemLp.toLp_add,←MemLp.toLp_const_smul,lp_power hp0]
    · rw [hmass]
  have hlower (i j : ℕ) : firstEigenvalue K p * energy p volume (m i j) ≤ energy p volume (H i j) := by
    have hd : fderiv ℝ (m i j) = H i j := by
      funext x
      exact ((((hf i).1.differentiable (by simp) x).hasFDerivAt.add
        ((hf j).1.differentiable (by simp) x).hasFDerivAt).const_smul (1/2:ℝ)).fderiv
    rw [←hd]
    have hsmooth : ContDiff ℝ ∞ (m i j) := ((hf i).1.add (hf j).1).const_smul (1/2:ℝ)
    apply eigenvalue_mul_mass (f := m i j) hK hsmooth _ hp0
    exact (tsupport_smul_subset_right (fun _ : Plane => (1/2:ℝ)) (f i+f j)).trans
      ((tsupport_add ..).trans (union_subset (hf i).2.1 (hf j).2.1))
  have hnonneg (i j : ℕ) : energy p volume (H i j) ≤ (energy p volume (D i)+energy p volume (D j))/2 := by
    have hi := energy_integrable hp0 (hDm i)
    have hj := energy_integrable hp0 (hDm j)
    have h := integral_mono (energy_integrable hp0 (hHm i j)) ((hi.add hj).div_const 2)
      (fun x => sub_nonneg.mp (deficit_nonneg hp (D i x) (D j x)))
    simpa only [energy,integral_div,Pi.add_apply,integral_add hi hj] using h
  have hlim := ((he.comp fstlim).add (he.comp sndlim)).div_const 2
  have hub := hlim.sub (hmid.const_mul (firstEigenvalue K p))
  have hgap : Tendsto (fun ij : ℕ × ℕ => (energy p volume (D ij.1)+energy p volume (D ij.2))/2 -
      energy p volume (H ij.1 ij.2)) atTop (𝓝 0) := by
    apply squeeze_zero (fun ij : ℕ × ℕ => sub_nonneg.mpr (hnonneg ij.1 ij.2))
      (g := fun ij : ℕ × ℕ => (energy p volume (D ij.1)+energy p volume (D ij.2))/2 -
        firstEigenvalue K p*energy p volume (m ij.1 ij.2))
      (fun ij => sub_le_sub_left (hlower ij.1 ij.2) _)
    exact (show (firstEigenvalue K p+firstEigenvalue K p)/2-firstEigenvalue K p*1=0 by ring) ▸ hub
  obtain ⟨B,hB⟩ := he.bddAbove_range
  have hc := gradients_cauchy hp D hDm (fun n => hB (mem_range_self n)) hgap
  obtain ⟨G,hG⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨G,⟨(Lp.memLp U),(Lp.memLp G),f,fun n => ⟨(hf n).1,(hf n).2.1⟩,lp_limit hm hU,lp_limit hDm hG⟩,?_,?_,lp_limit hDm hG⟩
  · rw [←lp_power hp0 (Lp.memLp U),Lp.toLp_coeFn]; exact hmass
  · rw [←lp_power hp0 (Lp.memLp G),Lp.toLp_coeFn]
    apply tendsto_nhds_unique ((Real.continuous_rpow_const hp0.le).continuousAt.tendsto.comp hG.norm)
    apply he.congr
    intro n
    exact (lp_power hp0 (hDm n)).symm

set_option maxHeartbeats 950000 in
theorem attained_of_value_limit {K : Set Plane} (hK : IsCompact K) {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (f : ℕ → Plane → ℝ)
    (hf : ∀ n, ContDiff ℝ ∞ (f n) ∧ tsupport (f n) ⊆ interior K ∧ energy p volume (f n) = 1)
    (he : Tendsto (fun n => energy p volume (fderiv ℝ (f n))) atTop (𝓝 (firstEigenvalue K p)))
    (hm : ∀ n, MemLp (f n) (ENNReal.ofReal p) volume)
    (U : Lp ℝ (ENNReal.ofReal p) volume) (hU : Tendsto (fun n => (hm n).toLp (f n)) atTop (𝓝 U)) :
    ∃ G : Lp (Plane →L[ℝ] ℝ) (ENNReal.ofReal p) volume,
      ZeroTraceTrial K p U G ∧ energy p volume (U : Plane → ℝ) = 1 ∧
      energy p volume (G : Plane → Plane →L[ℝ] ℝ) = firstEigenvalue K p := by
  obtain ⟨G,hz,hmass,henergy,_⟩ := attained_with_gradient_limit hK hp f hf he hm U hU
  exact ⟨G,hz,hmass,henergy⟩

end BlaschkeLebesgue.GroundStateLimit

end

section

open Set Function MeasureTheory Metric Filter

open scoped ContDiff Topology ENNReal

open OMA.S_arxiv_2011_07244

namespace BlaschkeLebesgue.RellichCompactness

lemma norm_integral_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {p : ℝ} (hp : 1 ≤ p) {f : α → ℝ} (hf : Integrable f μ)
    (hfp : Integrable (fun s => ‖f s‖ ^ p) μ) :
    ‖∫ s, f s ∂μ‖ ^ p ≤ ∫ s, ‖f s‖ ^ p ∂μ := by
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  apply (Real.rpow_le_rpow (norm_nonneg _) (norm_integral_le_integral_norm f) hp0).trans
  exact (convexOn_rpow hp).map_integral_le
    ((continuous_id.rpow_const fun _ => Or.inr hp0).continuousOn) isClosed_Ici
    (ae_of_all μ fun x => norm_nonneg (f x)) hf.norm hfp

private lemma segment_bound {p : ℝ} (hp : 1 ≤ p) {u : Plane → ℝ} (hu : ContDiff ℝ 1 u)
    (x h : Plane) :
    ‖u (x+h) - u x‖ ^ p ≤ ‖h‖ ^ p *
      ∫ s in Ioc (0:ℝ) 1, ‖fderiv ℝ u (x + s • h)‖ ^ p := by
  let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) 1)
  let : IsProbabilityMeasure μ := ⟨by simp [μ,Real.volume_Ioc]⟩
  let D := fun s : ℝ => fderiv ℝ u (x + s • h)
  let g := fun s : ℝ => D s h
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hD : Continuous D := (hu.continuous_fderiv (by simp)).comp (by fun_prop)
  have hg : Continuous g := hD.clm_apply continuous_const
  have hpow : Continuous (fun s => ‖g s‖ ^ p) := hg.norm.rpow_const fun _ => Or.inr hp0
  have hDpow : Continuous (fun s => ‖D s‖ ^ p) := hD.norm.rpow_const fun _ => Or.inr hp0
  have hi {a : ℝ → ℝ} (ha : Continuous a) : Integrable a μ :=
    ha.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hderiv (s : ℝ) : HasDerivAt (fun t : ℝ => u (x + t • h)) (g s) s := by
    have hline : HasDerivAt (fun t : ℝ => x + t • h) h s := by
      simpa using (((hasDerivAt_id s).smul_const h).const_add x)
    exact ((hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hline)
  have hft : ∫ s, g s ∂μ = u (x+h)-u x := by
    simpa [μ, intervalIntegral.integral_of_le zero_le_one] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
        (fun s _ => hderiv s) (hg.intervalIntegrable _ _))
  rw [← hft]
  refine (norm_integral_rpow_le hp (hi hg) (hi hpow)).trans ?_
  change (∫ s, ‖g s‖ ^ p ∂μ) ≤ ‖h‖ ^ p * ∫ s, ‖D s‖ ^ p ∂μ
  rw [← integral_const_mul]
  apply integral_mono (hi hpow) ((hi hDpow).const_mul _)
  intro s
  have hh := Real.rpow_le_rpow (norm_nonneg _) ((D s).le_opNorm h) hp0
  simpa [Real.mul_rpow (norm_nonneg _) (norm_nonneg _), mul_comm] using hh

lemma integrable_translates {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] [SecondCountableTopology α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : Plane → ℝ} (hf : Continuous f) (hi : Integrable f)
    {T : α → Plane} (hT : Continuous T) :
    Integrable (fun z : α × Plane => f (z.2 + T z.1)) (μ.prod volume) := by
  apply (integrable_prod_iff (hf.comp (continuous_snd.add (hT.comp continuous_fst))
    ).aestronglyMeasurable).2
  constructor
  · exact ae_of_all _ fun s => ((measurePreserving_add_right volume (T s)).integrable_comp_emb
      (MeasurableEquiv.addRight (T s)).measurableEmbedding).2 hi
  · change Integrable (fun s => ∫ x, ‖f (x + T s)‖) μ
    simpa only [integral_add_right_eq_self (fun x => ‖f x‖)] using
      (integrable_const (μ := μ) (∫ x, ‖f x‖))

set_option maxHeartbeats 300000 in
theorem translate_energy_le {p : ℝ} (hp : 1 ≤ p) {u : Plane → ℝ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (h : Plane) :
    (∫ x, ‖u (x+h) - u x‖ ^ p) ≤ ‖h‖ ^ p * ∫ x, ‖fderiv ℝ u x‖ ^ p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) 1)
  let : IsProbabilityMeasure μ := ⟨by simp [μ,Real.volume_Ioc]⟩
  let E := fun x => ‖fderiv ℝ u x‖ ^ p
  have hE : Continuous E := (hu.continuous_fderiv (by simp)).norm.rpow_const fun _ => Or.inr hp0.le
  have hEI : Integrable E :=
    hE.integrable_of_hasCompactSupport ((hc.fderiv ℝ).norm.rpow_const hp0.ne')
  have hF : Integrable (fun z : ℝ × Plane => E (z.2 + z.1 • h)) (μ.prod volume) := integrable_translates (α := ℝ) (μ := μ) (f := E) (T := fun s : ℝ => s • h) hE hEI (continuous_id.smul continuous_const : Continuous (fun s : ℝ => s • h))
  have hdiff : Continuous (fun x => u (x+h)-u x) :=
    (hu.continuous.comp (continuous_id.add continuous_const)).sub hu.continuous
  have hcompact : HasCompactSupport (fun x => u (x+h)-u x) :=
    (hc.comp_homeomorph (Homeomorph.addRight h)).sub hc
  have hDi : Integrable (fun x => ‖u (x+h)-u x‖ ^ p) := (hdiff.norm.rpow_const fun _ => Or.inr hp0.le
    ).integrable_of_hasCompactSupport (hcompact.norm.rpow_const hp0.ne')
  have hswap := integral_integral_swap (μ := μ) (ν := volume)
    (f := fun (s : ℝ) (x : Plane) => E (x + s • h)) hF
  calc
    _ ≤ ∫ x, ‖h‖ ^ p * ∫ s, E (x + s • h) ∂μ :=
      integral_mono hDi ((Integrable.integral_prod_right (f := fun z : ℝ × Plane => E (z.2 + z.1 • h)) hF).const_mul _) fun x => segment_bound hp hu x h
    _ = _ := by
      rw [integral_const_mul, ← hswap]
      simp only [integral_add_right_eq_self E, integral_const, probReal_univ, one_smul]
      rfl

noncomputable def kernelMeasure (φ : ContDiffBump (0 : Plane)) : Measure Plane :=
  volume.withDensity fun s => ENNReal.ofReal (φ.normed volume s)

instance (φ : ContDiffBump (0 : Plane)) : IsProbabilityMeasure (kernelMeasure φ) where
  measure_univ := by
    rw [kernelMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal φ.integrable_normed
        (ae_of_all _ φ.nonneg_normed), φ.integral_normed, ENNReal.ofReal_one]

lemma kernelMeasure_ae_norm (φ : ContDiffBump (0 : Plane)) :
    ∀ᵐ s ∂kernelMeasure φ, ‖s‖ ≤ φ.rOut := by
  apply (ae_withDensity_iff φ.continuous_normed.measurable.ennreal_ofReal).2
  filter_upwards with s hs
  have hmem : s ∈ support (φ.normed volume) := fun h => hs (by simp [h])
  rw [φ.support_normed_eq] at hmem
  exact (show ‖s‖ < φ.rOut by simpa [mem_ball] using hmem).le

lemma smooth_eq_kernel_integral (φ : ContDiffBump (0 : Plane)) (u : Plane → ℝ) (x : Plane) :
    TrialMollification.smooth φ u x = ∫ s, u (x-s) ∂kernelMeasure φ := by
  rw [kernelMeasure, integral_withDensity_eq_integral_toReal_smul
    φ.continuous_normed.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (φ.nonneg_normed _), smul_eq_mul]
  rfl

private lemma translated_difference_integrable {μ : Measure Plane} [IsFiniteMeasure μ]
    {p : ℝ} (hp : 0 < p) {u : Plane → ℝ} (hu : Continuous u) (hc : HasCompactSupport u) :
    Integrable (fun z : Plane × Plane => ‖u (z.2 - z.1) - u z.2‖ ^ p) (μ.prod volume) := by
  let q := ENNReal.ofReal p
  have hq0 : q ≠ 0 := by simp [q,hp]
  have hqt : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq : q.toReal = p := ENNReal.toReal_ofReal hp.le
  let P := fun y => ‖u y‖ ^ p
  have hP : Continuous P := hu.norm.rpow_const fun _ => Or.inr hp.le
  have hi : Integrable P := hP.integrable_of_hasCompactSupport (hc.norm.rpow_const hp.ne')
  have hA : MemLp (fun z : Plane × Plane => u (z.2 - z.1)) q (μ.prod volume) := by
    apply (integrable_norm_rpow_iff (hu.comp (continuous_snd.sub continuous_fst)
      ).aestronglyMeasurable hq0 hqt).1
    rw [hq]
    change Integrable (fun z : Plane × Plane => P (z.2-z.1)) (μ.prod volume)
    simpa only [sub_eq_add_neg] using
      (integrable_translates (μ := μ) (f := P) (T := fun s : Plane => -s) hP hi continuous_neg)
  have hB : MemLp (fun z : Plane × Plane => u z.2) q (μ.prod volume) := by
    apply (integrable_norm_rpow_iff (hu.comp continuous_snd).aestronglyMeasurable hq0 hqt).1
    rw [hq]
    change Integrable (fun z : Plane × Plane => P z.2) (μ.prod volume)
    simpa only [add_zero] using
      (integrable_translates (μ := μ) (f := P) (T := fun _ : Plane => 0) hP hi (continuous_const : Continuous (fun _ : Plane => (0 : Plane))))
  simpa only [hq,Pi.sub_apply] using (hA.sub hB).integrable_norm_rpow hq0 hqt

theorem smooth_energy_error {p : ℝ} (hp : 1 ≤ p) {u : Plane → ℝ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (φ : ContDiffBump (0 : Plane)) :
    (∫ x, ‖TrialMollification.smooth φ u x - u x‖ ^ p) ≤
      φ.rOut ^ p * ∫ x, ‖fderiv ℝ u x‖ ^ p := by
  let μ := kernelMeasure φ
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hu.continuous
  have hsub (x : Plane) : MemLp (fun s => u (x-s)-u x) (ENNReal.ofReal p) μ := by
    apply (memLp_top_of_bound _ (C+C) _).mono_exponent le_top
    · exact ((hu.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const
        ).aestronglyMeasurable
    · exact ae_of_all _ fun s => (norm_sub_le _ _).trans (add_le_add (hC _) (hC _))
  have hpow (x : Plane) : Integrable (fun s => ‖u (x-s)-u x‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      (hsub x).integrable_norm_rpow (by simp [hp0]) ENNReal.ofReal_ne_top
  have hlocal (x : Plane) : ‖TrialMollification.smooth φ u x - u x‖ ^ p ≤
      ∫ s, ‖u (x-s)-u x‖ ^ p ∂μ := by
    have hi : Integrable (fun s => u (x-s)) μ := Integrable.of_bound
      (hu.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable C
      (ae_of_all _ fun s => hC _)
    have hI := (norm_integral_rpow_le hp (hi.sub (integrable_const (u x))) (hpow x))
    simpa only [integral_sub hi (integrable_const (u x)), integral_const, probReal_univ,
      one_smul, smooth_eq_kernel_integral, Pi.sub_apply] using hI
  have hF : Integrable (fun z : Plane × Plane => ‖u (z.2-z.1) - u z.2‖ ^ p) (μ.prod volume) :=
    translated_difference_integrable hp0 hu.continuous hc
  have hsm := (TrialMollification.contDiff_smooth φ hu.continuous).continuous
  have hsc : HasCompactSupport (TrialMollification.smooth φ u) :=
    φ.hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hc
  have hi : Integrable (fun x => ‖TrialMollification.smooth φ u x-u x‖ ^ p) :=
    ((hsm.sub hu.continuous).norm.rpow_const fun _ => Or.inr hp0.le).integrable_of_hasCompactSupport
      ((hsc.sub hc).norm.rpow_const hp0.ne')
  calc
    _ ≤ ∫ x, ∫ s, ‖u (x-s) - u x‖ ^ p ∂μ :=
      integral_mono hi hF.integral_prod_right hlocal
    _ = ∫ s, (∫ x, ‖u (x-s) - u x‖ ^ p) ∂μ :=
      (integral_integral_swap (f := fun s x => ‖u (x-s)-u x‖ ^ p) hF).symm
    _ ≤ ∫ _ : Plane, φ.rOut ^ p * (∫ x, ‖fderiv ℝ u x‖ ^ p) ∂μ := by
      apply integral_mono_ae hF.integral_prod_left (integrable_const _)
      filter_upwards [kernelMeasure_ae_norm φ] with s hs
      have hb := translate_energy_le hp hu hc (-s)
      rw [norm_neg] at hb
      simp only [sub_eq_add_neg]
      exact hb.trans <|
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg s) hs hp0.le)
          (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _)
    _ = _ := by simp

end BlaschkeLebesgue.RellichCompactness

end

section

open Set Function MeasureTheory Metric Filter

open scoped ContDiff Topology ENNReal NNReal BoundedContinuousFunction

open OMA.S_arxiv_2011_07244

namespace BlaschkeLebesgue.RellichCompactness

private lemma norm_integral_of_common_support {K : Set Plane} (hK : IsCompact K)
    {p M : ℝ} (hp : 1 ≤ p) {u : Plane → ℝ} (hu : Continuous u)
    (hc : tsupport u ⊆ K) (hM : (∫ x, ‖u x‖ ^ p) ≤ M) :
    (∫ x, ‖u x‖) ≤ volume.real K + M := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hcs : HasCompactSupport u := hK.of_isClosed_subset isClosed_closure hc
  have hi : Integrable u := hu.integrable_of_hasCompactSupport hcs
  have hpi : Integrable (fun x => ‖u x‖ ^ p) := (hu.norm.rpow_const fun _ => Or.inr hp0.le
    ).integrable_of_hasCompactSupport (hcs.norm.rpow_const hp0.ne')
  have hzero (x : Plane) (hx : x ∉ K) : u x = 0 :=
    notMem_support.mp (fun h => hx (hc (subset_closure h)))
  have hI : IntegrableOn (fun _ : Plane => (1:ℝ)) K := integrableOn_const hK.measure_lt_top.ne
  calc
    _ = ∫ x in K, ‖u x‖ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hzero x hx]).symm
    _ ≤ ∫ x in K, (1+‖u x‖ ^ p) := by
      apply integral_mono hi.norm.integrableOn (hI.add hpi.integrableOn)
      intro x
      change ‖u x‖ ≤ 1+‖u x‖ ^ p
      rcases le_total ‖u x‖ 1 with h|h
      · linarith [Real.rpow_nonneg (norm_nonneg (u x)) p]
      · have hle := Real.rpow_le_rpow_of_exponent_le h hp
        rw [Real.rpow_one] at hle
        linarith
    _ = volume.real K + ∫ x, ‖u x‖ ^ p := by
      rw [integral_add hI hpi.integrableOn, setIntegral_const,
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (f := fun x => ‖u x‖ ^ p)
          (fun x hx => by simp [hzero x hx, hp0.ne'])]
      simp
    _ ≤ _ := add_le_add le_rfl hM

private lemma smooth_eq_swapped (φ : ContDiffBump (0 : Plane)) (u : Plane → ℝ) (x : Plane) :
    TrialMollification.smooth φ u x = ∫ t, φ.normed volume (x-t) * u t :=
  convolution_eq_swap (ContinuousLinearMap.lsmul ℝ ℝ)

private lemma smoothed_uniform_bounds (φ : ContDiffBump (0 : Plane)) {M : ℝ} (hM : 0 ≤ M) :
    ∃ (B : ℝ) (D : ℝ≥0), ∀ {u : Plane → ℝ}, Continuous u → HasCompactSupport u →
      (∫ t, ‖u t‖) ≤ M → (∀ x, ‖TrialMollification.smooth φ u x‖ ≤ B) ∧
      LipschitzWith D (TrialMollification.smooth φ u) := by
  obtain ⟨C,hC⟩ := (φ.hasCompactSupport_normed (μ := volume)).exists_bound_of_continuous φ.continuous_normed
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (φ.hasCompactSupport_normed (μ := volume))
    (φ.contDiff_normed (n := 1)) (by simp)
  refine ⟨C*M,L*⟨M,hM⟩,?_⟩
  intro u hu hc hI
  have hi : Integrable u := hu.integrable_of_hasCompactSupport hc
  have hj (x : Plane) : Integrable (fun t => φ.normed volume (x-t) * u t) :=
    hi.bdd_mul (φ.continuous_normed.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun t => hC _)
  constructor
  · intro x
    rw [smooth_eq_swapped]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ t, C * ‖u t‖ := by
        apply integral_mono (hj x).norm (hi.norm.const_mul _)
        intro t
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hI hC0
  · apply lipschitzWith_iff_dist_le_mul.2
    intro x y
    rw [dist_eq_norm, smooth_eq_swapped, smooth_eq_swapped, ← integral_sub (hj x) (hj y)]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ t, (L * dist x y) * ‖u t‖ := by
        apply integral_mono ((hj x).sub (hj y)).norm (hi.norm.const_mul _)
        intro t
        change ‖φ.normed volume (x-t) * u t - φ.normed volume (y-t) * u t‖ ≤ _
        rw [← sub_mul]
        apply (norm_mul_le _ _).trans
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        simpa only [← dist_eq_norm, dist_sub_right] using hL.dist_le_mul (x-t) (y-t)
      _ ≤ _ := by
        rw [integral_const_mul]
        have := mul_le_mul_of_nonneg_left hI (mul_nonneg L.coe_nonneg (dist_nonneg (x := x) (y := y)))
        change (↑L * dist x y) * (∫ t, ‖u t‖) ≤ (↑L * M) * dist x y
        linarith only [this, mul_right_comm (L:ℝ) M (dist x y)]

private lemma totallyBounded_transfer {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    (f : ℕ → A) (g : ℕ → B) {C : ℝ} (hC : 0 ≤ C) (hg : TotallyBounded (range g))
    (h : ∀ i j, dist (f i) (f j) ≤ C * dist (g i) (g j)) : TotallyBounded (range f) := by
  classical
  apply Metric.totallyBounded_iff.2
  intro ε hε
  have hpos : 0 < C+1 := by linarith
  obtain ⟨S,hS,hSf,hnet⟩ := Metric.finite_approx_of_totallyBounded hg _ (div_pos hε hpos)
  refine ⟨(fun b => f (invFun g b)) '' S, hSf.image _, ?_⟩
  rintro _ ⟨i,rfl⟩
  obtain ⟨b,hb,hnear⟩ := mem_iUnion₂.1 (hnet (mem_range_self i))
  refine mem_iUnion₂.2 ⟨_,mem_image_of_mem _ hb,?_⟩
  apply (h i _).trans_lt
  rw [invFun_eq (hS hb)]
  have hh := (lt_div_iff₀ hpos).1 (show dist (g i) b < ε/(C+1) from hnear)
  nlinarith [dist_nonneg (x := g i) (y := b)]

private lemma range_totallyBounded_Lp {q : ℝ≥0∞} [Fact (1 ≤ q)] {K : Set Plane}
    (hK : IsCompact K) {v : ℕ → Plane → ℝ} {D : ℝ≥0} (hv : ∀ n, LipschitzWith D (v n))
    (hs : ∀ n, tsupport (v n) ⊆ K) {B : ℝ} (hb : ∀ n x, ‖v n x‖ ≤ B)
    (hm : ∀ n, MemLp (v n) q volume) : TotallyBounded (range (fun n => (hm n).toLp (v n))) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let w (n : ℕ) : K →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => v n x, (hv n).continuous.comp continuous_subtype_val⟩
  have hw : TotallyBounded (range w) := by
    apply TotallyBounded.subset subset_closure
    apply IsCompact.totallyBounded
    apply BoundedContinuousFunction.arzela_ascoli (closedBall (0:ℝ) B) (isCompact_closedBall _ _)
    · rintro _ x ⟨n,rfl⟩
      simpa [mem_closedBall, w] using hb n x
    · apply (LipschitzWith.uniformEquicontinuous _ D _).equicontinuous
      rintro ⟨_,n,rfl⟩
      change LipschitzWith D (v n ∘ (Subtype.val : K → Plane))
      simpa only [mul_one] using (hv n).comp (isometry_subtype_coe.lipschitz)
  let χ := K.indicator fun _ => (1:ℝ)
  have hχ : MemLp χ q volume := memLp_indicator_const _ hK.measurableSet _ (Or.inr hK.measure_lt_top.ne)
  apply totallyBounded_transfer _ w (C := (eLpNorm χ q volume).toReal) ENNReal.toReal_nonneg hw
  intro i j
  have hpoint (x : Plane) : ‖(v i - v j) x‖ ≤ dist (w i) (w j) * ‖χ x‖ := by
    by_cases hx : x ∈ K
    · simp only [χ, indicator_of_mem hx, norm_one, mul_one, Pi.sub_apply, ← dist_eq_norm]
      exact BoundedContinuousFunction.dist_coe_le_dist (f := w i) (g := w j) ⟨x,hx⟩
    · have hn (n : ℕ) : v n x = 0 := notMem_support.mp (fun h => hx (hs n (subset_closure h)))
      simp [χ, hx, hn, Pi.sub_apply]
  rw [dist_edist, Lp.edist_toLp_toLp]
  have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all volume hpoint) q
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hχ.eLpNorm_ne_top) he
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal dist_nonneg, mul_comm] using hr

theorem smooth_trials_lp_precompact {p M E : ℝ} (hp : 1 ≤ p) {K : Set Plane} (hK : IsCompact K)
    (u : ℕ → Plane → ℝ) (hu : ∀ n, ContDiff ℝ 1 (u n)) (hc : ∀ n, tsupport (u n) ⊆ K)
    (hm : ∀ n, (∫ x, ‖u n x‖ ^ p) ≤ M) (he : ∀ n, (∫ x, ‖fderiv ℝ (u n) x‖ ^ p) ≤ E) :
    ∃ (v : Plane → ℝ) (σ : ℕ → ℕ), StrictMono σ ∧ MemLp v (ENNReal.ofReal p) volume ∧
      Tendsto (fun n => lpNorm (u (σ n) - v) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  let q := ENNReal.ofReal p
  let : Fact (1 ≤ q) := ⟨by simpa [q] using ENNReal.ofReal_le_ofReal hp⟩
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hM : 0 ≤ M := (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _).trans (hm 0)
  have hE : 0 ≤ E := (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _).trans (he 0)
  have hcs (n) : HasCompactSupport (u n) := hK.of_isClosed_subset isClosed_closure (hc n)
  have hmu (n) : MemLp (u n) q volume := (hu n).continuous.memLp_of_hasCompactSupport (hcs n)
  let U (n : ℕ) := (hmu n).toLp (u n)
  have hTB : TotallyBounded (range U) := by
    apply Metric.totallyBounded_iff.2
    intro ε hε
    let A := E ^ p⁻¹
    have hA : 0 ≤ A := Real.rpow_nonneg hE _
    let r := (ε/2)/(A+1)
    have hr : 0 < r := div_pos (half_pos hε) (by linarith)
    let φ : ContDiffBump (0 : Plane) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
    let v n := TrialMollification.smooth φ (u n)
    have hcv n : Continuous (v n) := (TrialMollification.contDiff_smooth φ (hu n).continuous).continuous
    have hsv n : tsupport (v n) ⊆ cthickening φ.rOut K :=
      (TrialMollification.tsupport_smooth_subset φ (u n)).trans (cthickening_subset_of_subset _ (hc n))
    have hcv' n : HasCompactSupport (v n) := hK.cthickening.of_isClosed_subset isClosed_closure (hsv n)
    have hmv n : MemLp (v n) q volume := (hcv n).memLp_of_hasCompactSupport (hcv' n)
    let V (n : ℕ) := (hmv n).toLp (v n)
    have hL1 n := norm_integral_of_common_support hK hp (hu n).continuous (hc n) (hm n)
    obtain ⟨B,D,hD⟩ := smoothed_uniform_bounds φ (add_nonneg measureReal_nonneg hM)
    have hV : TotallyBounded (range V) := range_totallyBounded_Lp hK.cthickening
      (fun n => (hD (hu n).continuous (hcs n) (hL1 n)).2) hsv
      (fun n => (hD (hu n).continuous (hcs n) (hL1 n)).1) hmv
    have hclose n : dist (V n) (U n) < ε/2 := by
      have hloc := (smooth_energy_error hp (hu n) (hcs n) φ).trans
        (mul_le_mul_of_nonneg_left (he n) (Real.rpow_nonneg φ.rOut_pos.le p))
      have hroot := Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) p)
        hloc (inv_nonneg.mpr hp0.le)
      rw [Real.mul_rpow (Real.rpow_nonneg φ.rOut_pos.le _) hE, ← Real.rpow_mul φ.rOut_pos.le,
        mul_inv_cancel₀ hp0.ne', Real.rpow_one] at hroot
      rw [dist_eq_norm]
      change ‖(hmv n).toLp (v n) - (hmu n).toLp (u n)‖ < ε/2
      rw [← MemLp.toLp_sub, Lp.norm_toLp, toReal_eLpNorm ((hmv n).sub (hmu n)).1,
        lpNorm_eq_integral_norm_rpow_toReal (by simp [q,hp0]) (by simp [q]) ((hmv n).sub (hmu n)).1]
      simp only [q,ENNReal.toReal_ofReal hp0.le,Pi.sub_apply]
      apply hroot.trans_lt
      change r*A < ε/2
      have hscale : r*(A+1) = ε/2 := div_mul_cancel₀ _ (by linarith)
      linarith
    obtain ⟨S,hS,hnet⟩ := Metric.totallyBounded_iff.1 hV _ (half_pos hε)
    refine ⟨S,hS,?_⟩
    rintro _ ⟨n,rfl⟩
    obtain ⟨a,ha,hnear⟩ := mem_iUnion₂.1 (hnet (mem_range_self n))
    refine mem_iUnion₂.2 ⟨a,ha,?_⟩
    change dist (U n) a < ε
    have hh : dist (V n) a < ε/2 := hnear
    have hh' := hclose n
    rw [dist_comm] at hh'
    linarith [dist_triangle (U n) (V n) a]
  have hcompact := hTB.closure.isCompact_of_isComplete isClosed_closure.isComplete
  obtain ⟨v,_,σ,hσ,hlim⟩ := hcompact.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  refine ⟨v,σ,hσ,Lp.memLp v,?_⟩
  have hz := (tendsto_iff_dist_tendsto_zero.1 hlim)
  apply hz.congr
  intro n
  have hv : (Lp.memLp v).toLp (v : Plane → ℝ) = v := by simp
  change dist (U (σ n)) v = _
  conv_lhs => rw [← hv, dist_eq_norm]
  change ‖(hmu _).toLp _ - (Lp.memLp v).toLp _‖ = _
  rw [← MemLp.toLp_sub, Lp.norm_toLp, toReal_eLpNorm ((hmu _).sub (Lp.memLp v)).1]

theorem smooth_trials_precompact_toLp {p M E : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p)
    {K : Set Plane} (hK : IsCompact K) (u : ℕ → Plane → ℝ)
    (hu : ∀ n, ContDiff ℝ 1 (u n)) (hc : ∀ n, tsupport (u n) ⊆ K)
    (hm : ∀ n, (∫ x, ‖u n x‖ ^ p) ≤ M) (he : ∀ n, (∫ x, ‖fderiv ℝ (u n) x‖ ^ p) ≤ E)
    (hLp : ∀ n, MemLp (u n) (ENNReal.ofReal p) volume) :
    ∃ (V : Lp ℝ (ENNReal.ofReal p) volume) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (fun n => (hLp (σ n)).toLp (u (σ n))) atTop (𝓝 V) := by
  obtain ⟨v,σ,hσ,hv,hlim⟩ := smooth_trials_lp_precompact hp hK u hu hc hm he
  refine ⟨hv.toLp v,σ,hσ,tendsto_iff_dist_tendsto_zero.2 (hlim.congr fun n => ?_)⟩
  rw [dist_eq_norm,← MemLp.toLp_sub,Lp.norm_toLp,toReal_eLpNorm ((hLp _).sub hv).1]

end BlaschkeLebesgue.RellichCompactness

end

section

open Set Function Filter MeasureTheory Metric

open scoped ContDiff Topology ENNReal

open OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.Caps BlaschkeLebesgue.GroundStateConvexity

namespace BlaschkeLebesgue.SymmetricMinimizers

theorem normalize_smooth_trial {K : Set Plane} (hK : IsCompact K) {p a : ℝ} (hp : 0 < p)
    {f : Plane → ℝ} (hn : f ≠ 0) (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ interior K)
    (hqa : (∫ x, ‖fderiv ℝ f x‖ ^ p) / (∫ x, |f x| ^ p) < a) :
    ∃ s : ℝ, 0 < s ∧ ContDiff ℝ ∞ (s • f) ∧ tsupport (s • f) ⊆ interior K ∧
      energy p volume (s • f) = 1 ∧ energy p volume (fderiv ℝ (s • f)) < a := by
  let m := energy p volume f
  let e := energy p volume (fderiv ℝ f)
  have hmass : 0 < m := by
    simpa [m,energy,Real.norm_eq_abs] using smoothRayleigh_den_pos hf
      (hK.of_isClosed_subset (isClosed_tsupport _) (hs.trans interior_subset)) hn hp
  have hq' : e/m < a := by simpa [e,m,energy,Real.norm_eq_abs] using hqa
  let s := m^(-(p⁻¹))
  have hspos : 0 ≤ s := Real.rpow_nonneg hmass.le _
  have hsp : s^p = m⁻¹ := by
    rw [show s=m^(-(p⁻¹)) from rfl,← Real.rpow_mul hmass.le,
      neg_mul,inv_mul_cancel₀ hp.ne',Real.rpow_neg_one]
  have hscale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : Plane → E) :
      energy p volume (s • v) = s^p*energy p volume v := by
    unfold energy
    simp only [Pi.smul_apply, norm_smul_of_nonneg hspos, Real.mul_rpow hspos (norm_nonneg _),
      integral_const_mul]
  let g := s • f
  have hg (x : Plane) : fderiv ℝ g x = s • fderiv ℝ f x :=
    ((hf.differentiable (by simp) x).hasFDerivAt.const_smul s).fderiv
  refine ⟨s,Real.rpow_pos_of_pos hmass _,hf.const_smul s, ?_, ?_, ?_⟩
  · exact (closure_minimal (fun x hx => subset_closure (show x ∈ Function.support f by
      contrapose! hx
      simp [Function.mem_support] at hx ⊢
      simp [hx])) (isClosed_tsupport f)).trans hs
  · rw [hscale f,hsp,← show m = energy p volume f from rfl,inv_mul_cancel₀ hmass.ne']
  · change energy p volume (fderiv ℝ g) < a
    rw [show fderiv ℝ g = s • fderiv ℝ f from funext hg,hscale (fderiv ℝ f),hsp]
    simpa only [div_eq_inv_mul] using hq'

theorem exists_symmetric_minimizing_sequence {G : Type*} [Group G] [Fintype G]
    (L : G →* (Plane ≃ₗᵢ[ℝ] Plane)) {K : Set Plane} (hK : IsCompact K)
    (hi : (interior K).Nonempty) (hL : ∀ g, (L g) ⁻¹' K = K) {p : ℝ} (hp : 1 < p) :
    ∃ f : ℕ → Plane → ℝ, (∀ n, ContDiff ℝ ∞ (f n) ∧ tsupport (f n) ⊆ interior K ∧
      energy p volume (f n) = 1 ∧ (∀ x, 0 ≤ f n x) ∧ (∀ g x, f n (L g x) = f n x)) ∧
      Tendsto (fun n => energy p volume (fderiv ℝ (f n))) atTop (𝓝 (firstEigenvalue K p)) := by
  let a (n : ℕ) := firstEigenvalue K p + 1/((n:ℝ)+1)
  have H n := SymmetricTrials.exists_nonnegative_invariant_trial L hK hi hL hp
    (show firstEigenvalue K p < a n from lt_add_of_pos_right _ (by positivity))
  choose f hn hf hs hpos hinv hq using H
  choose s hsn hsf hss hsm hse using
    (fun n => normalize_smooth_trial hK (zero_lt_one.trans hp) (hn n) (hf n) (hs n) (hq n))
  refine ⟨fun n => s n • f n, fun n => ⟨hsf n,hss n,hsm n,?_,?_⟩, ?_⟩
  · exact fun x => mul_nonneg (hsn n).le (hpos n x)
  · exact fun g x => congrArg (fun t => s n • t) (hinv n g x)
  · have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hlim.const_add (firstEigenvalue K p)) _ (fun n => (hse n).le)
    intro n
    simpa only [hsm n,mul_one] using MinimizingTrials.eigenvalue_mul_mass hK (hsf n) (hss n)
      (zero_lt_one.trans hp)

theorem exists_nonnegative_minimizing_sequence {K : Set Plane} (hK : IsCompact K)
    (hi : (interior K).Nonempty) {p : ℝ} (hp : 1 < p) :
    ∃ f : ℕ → Plane → ℝ, (∀ n, ContDiff ℝ ∞ (f n) ∧ tsupport (f n) ⊆ interior K ∧
      energy p volume (f n) = 1 ∧ ∀ x, 0 ≤ f n x) ∧
      Tendsto (fun n => energy p volume (fderiv ℝ (f n))) atTop (𝓝 (firstEigenvalue K p)) := by
  obtain ⟨f,hf,hlim⟩ := exists_symmetric_minimizing_sequence
    (1 : Unit →* (Plane ≃ₗᵢ[ℝ] Plane)) hK hi (fun _ => rfl) hp
  exact ⟨f, fun n => ⟨(hf n).1,(hf n).2.1,(hf n).2.2.1,(hf n).2.2.2.1⟩,hlim⟩

lemma exists_ae_subseq {F : Type*} [NormedAddCommGroup F] {p : ℝ} (hp : 0 < p)
    {f : ℕ → Plane → F} {v : Plane → F} (hf : ∀ n, MemLp (f n) (ENNReal.ofReal p) volume)
    (hv : MemLp v (ENNReal.ofReal p) volume)
    (hlim : Tendsto (fun n => lpNorm (f n - v) (ENNReal.ofReal p) volume) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ x, Tendsto (fun n => f (σ n) x) atTop (𝓝 (v x)) := by
  apply TendstoInMeasure.exists_seq_tendsto_ae
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := ENNReal.ofReal p) (by simp [hp])
    (fun n => (hf n).1) hv.1
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  rw [ENNReal.ofReal_zero] at h
  apply h.congr
  intro n
  change ENNReal.ofReal (lpNorm _ _ _) = _
  rw [← toReal_eLpNorm ((hf n).sub hv).1, ENNReal.ofReal_toReal ((hf n).sub hv).eLpNorm_ne_top]

theorem nonnegative_lp_limit {p : ℝ} (hp : 0 < p) {f : ℕ → Plane → ℝ} {v : Plane → ℝ}
    (hf : ∀ n, MemLp (f n) (ENNReal.ofReal p) volume) (hv : MemLp v (ENNReal.ofReal p) volume)
    (hn : ∀ n x, 0 ≤ f n x)
    (hlim : Tendsto (fun n => lpNorm (f n - v) (ENNReal.ofReal p) volume) atTop (𝓝 0)) :
    ∀ᵐ x, 0 ≤ v x := by
  obtain ⟨σ,_,hs⟩ := exists_ae_subseq hp hf hv hlim
  filter_upwards [hs] with x hx
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hx (fun n => hn (σ n) x)

end BlaschkeLebesgue.SymmetricMinimizers

end

section

open Set Filter MeasureTheory Function

open scoped Topology ENNReal NNReal ContDiff

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.GroundStateConvexity

namespace BlaschkeLebesgue.ShapeVariation

theorem norm_control {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {q : ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C) {f : Plane → E} {g : Plane → F}
    (hf : MemLp f q volume) (hg : AEStronglyMeasurable g volume)
    (hb : ∀ᵐ x, ‖g x‖ ≤ C*‖f x‖) : lpNorm g q volume ≤ C*lpNorm f q volume := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := g) (g := f) hb q)
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC,toReal_eLpNorm hf.1,toReal_eLpNorm hg] using h

theorem small_scalar {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p C : ℝ}
    (hp : 0 < p) (a : ℕ → Plane → ℝ) (ha : ∀ n, AEStronglyMeasurable (a n) volume)
    (hb : ∀ n x, ‖a n x‖ ≤ C) (hz : ∀ᵐ x, Tendsto (fun n => a n x) atTop (𝓝 0))
    (G : Plane → E) (hG : MemLp G (ENNReal.ofReal p) volume) :
    Tendsto (fun n => lpNorm (fun x => a n x • G x) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => ∫ x, ‖a n x • G x‖^p) atTop (𝓝 0) := by
    have H := tendsto_integral_of_dominated_convergence (fun x => C^p*‖G x‖^p)
      (fun n => (Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable ((ha n).smul hG.1).norm) ((energy_integrable hp hG).const_mul (C^p))
      (fun n => Eventually.of_forall fun x => (show ‖‖a n x • G x‖^p‖ ≤ C^p*‖G x‖^p by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),norm_smul,
          Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (hb n x) hp.le)
          (Real.rpow_nonneg (norm_nonneg _) _)))
      (f := fun _ => (0:ℝ)) (hz.mono fun x hx => by
        simpa only [Pi.smul_apply',zero_smul,norm_zero,Real.zero_rpow hp.ne'] using
          ((hx.smul_const (G x)).norm.rpow_const (p := p) (Or.inr hp.le)))
    simpa only [Pi.smul_apply',integral_zero] using H
  have H := hlim.rpow_const (p := p⁻¹) (Or.inr (inv_nonneg.mpr hp.le))
  rw [Real.zero_rpow (inv_ne_zero hp.ne')] at H
  apply H.congr
  intro n
  change _ = lpNorm (a n • G) (ENNReal.ofReal p) volume
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp [hp]) (by simp) ((ha n).smul hG.1),
    ENNReal.toReal_ofReal hp.le]
  rfl

theorem zeroTrace_comp_of_approx {K : Set Plane} {p : ℝ} (hp : 1 ≤ p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hm : MemLp u (ENNReal.ofReal p) volume)
    (hG : MemLp G (ENNReal.ofReal p) volume) (f : ℕ → Plane → ℝ)
    (hf : ∀ n, ContDiff ℝ ∞ (f n)) (hcpt : ∀ n, HasCompactSupport (f n))
    (hu : Tendsto (fun n => lpNorm (f n-u) (ENNReal.ofReal p) volume) atTop (𝓝 0))
    (hg : Tendsto (fun n => lpNorm (fderiv ℝ (f n)-G) (ENNReal.ofReal p) volume) atTop (𝓝 0))
    {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (h0 : F 0 = 0) {C : ℝ≥0} (hB : ∀ t, ‖deriv F t‖ ≤ C)
    (hsupp : ∀ n, tsupport (F ∘ f n) ⊆ interior K) :
    ZeroTraceTrial K p (F ∘ u) (fun x => deriv F (u x) • G x) := by
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := by simpa [q] using ENNReal.ofReal_le_ofReal hp
  have hp0 := zero_lt_one.trans_le hp
  have hfm (n : ℕ) : MemLp (f n) q volume := (hf n).continuous.memLp_of_hasCompactSupport (hcpt n)
  have hgm (n : ℕ) : MemLp (fderiv ℝ (f n)) q volume :=
    ((hf n).continuous_fderiv (by simp)).memLp_of_hasCompactSupport ((hcpt n).fderiv ℝ)
  obtain ⟨σ,hσ,hae⟩ := SymmetricMinimizers.exists_ae_subseq hp0 hfm hm hu
  have hFd : Continuous (deriv F) := hF.continuous_deriv (by simp)
  have hLip : LipschitzWith C F := lipschitzWith_of_nnnorm_deriv_le (hF.differentiable (by simp))
    (fun t => by exact_mod_cast hB t)
  have hL (s t : ℝ) : ‖F s-F t‖ ≤ C*‖s-t‖ := by simpa only [← dist_eq_norm] using hLip.dist_le_mul s t
  have hval : MemLp (F ∘ u) q volume := hm.of_le_mul (hF.continuous.comp_aestronglyMeasurable hm.1)
    (.of_forall fun x => by simpa only [h0,sub_zero,comp_apply] using hL (u x) 0)
  have hweight := hFd.comp_aestronglyMeasurable hm.1
  have hgrad : MemLp (fun x => deriv F (u x) • G x) q volume := hG.of_le_mul (hweight.smul hG.1)
    (.of_forall fun x => by rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))
  have hdiff (i : ℕ) (x : Plane) : fderiv ℝ (F ∘ f i) x = deriv F (f i x) • fderiv ℝ (f i) x :=
    (((hF.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt x
      ((hf i).differentiable (by simp) x).hasFDerivAt).fderiv
  refine ⟨hval,hgrad,fun n => F ∘ f (σ n),fun n => ⟨hF.comp (hf _),hsupp _⟩,?_,?_⟩
  · apply squeeze_zero (fun _ => lpNorm_nonneg)
      (g := fun n => (C:ℝ)*lpNorm (f (σ n)-u) q volume)
      (fun n => norm_control C.coe_nonneg ((hfm _).sub hm)
        ((hF.continuous.comp_aestronglyMeasurable (hfm _).1).sub hval.1) (.of_forall fun x => hL _ _))
    simpa only [Function.comp_apply,q,mul_zero] using (hu.comp hσ.tendsto_atTop).const_mul (C:ℝ)
  · let D (n : ℕ) := fderiv ℝ (f (σ n))
    let a (n : ℕ) (x : Plane) := deriv F (f (σ n) x)
    let b (x : Plane) := deriv F (u x)
    let P (n : ℕ) (x : Plane) := a n x • (D n x-G x)
    let S (n : ℕ) (x : Plane) := (a n x-b x) • G x
    have ham (n : ℕ) : AEStronglyMeasurable (a n) volume :=
      hFd.comp_aestronglyMeasurable (hfm _).1
    have hdist (n : ℕ) : lpNorm (P n) q volume ≤ (C:ℝ)*lpNorm (D n-G) q volume :=
      norm_control C.coe_nonneg ((hgm _).sub hG) ((ham n).smul ((hgm _).sub hG).1)
        (.of_forall fun x => by change ‖a n x • (D n x-G x)‖ ≤ _; rw [norm_smul]
                                exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))
    have hpm (n : ℕ) : MemLp (P n) q volume := ((hgm (σ n)).sub hG).of_le_mul
      ((ham n).smul ((hgm _).sub hG).1) (.of_forall fun x => by
        rw [show P n x = a n x • (D n x-G x) from rfl,norm_smul]
        exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))
    have hrem := small_scalar hp0
      (fun n x => a n x-b x) (fun n => (ham n).sub hweight)
      (fun n x => (norm_sub_le _ _).trans (add_le_add (hB _) (hB _)))
      (hae.mono fun x hx => by simpa only [a,b,Function.comp_apply,sub_self] using ((hFd.tendsto _).comp hx).sub_const (b x)) G hG
    have hleft : Tendsto (fun n => lpNorm (P n) q volume) atTop (𝓝 0) :=
      squeeze_zero (fun _ => lpNorm_nonneg) hdist (by
        simpa only [D,q,Function.comp_apply,mul_zero] using (hg.comp hσ.tendsto_atTop).const_mul (C:ℝ))
    apply squeeze_zero (fun _ => lpNorm_nonneg)
      (g := fun n => lpNorm (P n) q volume+lpNorm (S n) q volume)
    · intro n
      have he : fderiv ℝ (F ∘ f (σ n))-(fun x => deriv F (u x) • G x) = P n+S n := by
        funext x
        change fderiv ℝ (F ∘ f (σ n)) x-b x • G x = a n x • (D n x-G x)+(a n x-b x) • G x
        rw [hdiff,smul_sub,sub_smul (a n x) (b x) (G x)]
        dsimp [D,a,b]
        abel
      rw [he]
      exact lpNorm_add_le (hpm n) hq
    · simpa only [add_zero] using hleft.add hrem

theorem ZeroTraceTrial.smooth_comp {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1 ≤ p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hu : ZeroTraceTrial K p u G)
    {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (h0 : F 0 = 0) {C : ℝ≥0}
    (hB : ∀ t, ‖deriv F t‖ ≤ C) :
    ZeroTraceTrial K p (F ∘ u) (fun x => deriv F (u x) • G x) := by
  obtain ⟨hm,hG,f,hf,hu,hg⟩ := hu
  apply zeroTrace_comp_of_approx hp hm hG f (fun n => (hf n).1)
    (fun n => hK.of_isClosed_subset (isClosed_tsupport _) ((hf n).2.trans interior_subset)) hu hg hF h0 hB
  exact fun n => (tsupport_comp_subset h0 _).trans (hf n).2

theorem ZeroTraceTrial.barrier_test {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1 ≤ p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    {b : Plane → ℝ} (hb : ContDiff ℝ ∞ b) (hb0 : ∀ x, 0 ≤ b x) (hc : HasCompactSupport b)
    {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (h0 : ∀ t ≤ 0, F t = 0) {C : ℝ≥0} (hB : ∀ t, ‖deriv F t‖ ≤ C) :
    ZeroTraceTrial K p (F ∘ (u-b)) (fun x => deriv F (u x-b x) • (G x-fderiv ℝ b x)) := by
  obtain ⟨hm,hG,f,hf,hu,hg⟩ := hz
  have hder (n : ℕ) : fderiv ℝ (f n-b) = fderiv ℝ (f n)-fderiv ℝ b := by
    funext x
    exact (((hf n).1.differentiable (by simp) x).hasFDerivAt.sub
      (hb.differentiable (by simp) x).hasFDerivAt).fderiv
  apply zeroTrace_comp_of_approx hp (hm.sub (hb.continuous.memLp_of_hasCompactSupport hc))
    (hG.sub ((hb.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hc.fderiv ℝ)))
    (fun n => f n-b) (fun n => (hf n).1.sub hb)
    (fun n => (show HasCompactSupport (f n) from
        hK.of_isClosed_subset (isClosed_tsupport _) ((hf n).2.trans interior_subset)).sub hc)
    (by simpa only [sub_sub_sub_cancel_right] using hu)
    (by simpa only [hder,sub_sub_sub_cancel_right] using hg) hF (h0 0 le_rfl) hB
  intro n
  apply (closure_mono (t := support (f n)) ?_).trans (hf n).2
  intro x hx
  contrapose! hx
  simp only [Function.mem_support,not_not] at hx ⊢
  change F (f n x-b x) = 0
  exact h0 _ (by simpa [hx] using hb0 x)

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Metric OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.Caps BlaschkeLebesgue.H2Endpoints BlaschkeLebesgue.CircularHexagons

namespace BlaschkeLebesgue.CircularSectors

def wedge (a b : Plane) : Set Plane := {x | ∃ l n : ℝ, 0 ≤ l ∧ 0 ≤ n ∧ x = l • a + n • b}

def point (e f : Plane) (s t : ℝ) : Plane := s • e + t • f

theorem inner_point {e f : Plane} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 1/2)
    (a b c d : ℝ) : inner ℝ (point e f a b) (point e f c d) = a*c+b*d+(a*d+b*c)/2 := by
  have hfe : inner ℝ f e = 1/2 := (real_inner_comm ..).trans hef
  simp only [point,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,he,hf,hef,hfe]
  ring

theorem point_sub (e f : Plane) (a b c d : ℝ) :
    point e f a b - point e f c d = point e f (a-c) (b-d) := by dsimp [point]; module

private theorem radial_coeff_le {a b c x : Plane} {l n : ℝ}
    (hn : 0 ≤ n) (hx : x ∈ closedBall c 1) (ha : dist a c = 1)
    (hapos : 0 < inner ℝ a (a-c)) (hbpos : 0 ≤ inner ℝ b (a-c))
    (hc : x = l • a + n • b) : l ≤ 1 := by
  have hxc : ‖x-c‖ ≤ 1 := by simpa [dist_eq_norm] using mem_closedBall.mp hx
  have hac : ‖a-c‖ = 1 := by simpa [dist_eq_norm] using ha
  have hh := real_inner_le_norm (x-c) (a-c)
  rw [hac,mul_one] at hh
  replace hh := hh.trans hxc
  have he : x-c = (l-1) • a + n • b + (a-c) := by rw [hc]; module
  rw [he,inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,hac] at hh
  by_contra! h
  nlinarith only [hh,mul_pos (sub_pos.mpr h) hapos,mul_nonneg hn hbpos]

theorem wedge_disk_subset_fan {a b c : Plane} {k m : ℝ} (hk : 0 ≤ k) (hm : 0 ≤ m)
    (hc : c = (-k) • a + (-m) • b) (ha : dist a c = 1) (hb : dist b c = 1)
    (haPos : 0 < inner ℝ a (a-c)) (hab : 0 ≤ inner ℝ a (b-c))
    (hbPos : 0 < inner ℝ b (b-c)) (hba : 0 ≤ inner ℝ b (a-c)) :
    wedge a b ∩ closedBall c 1 ⊆ radialFan a b := by
  rintro x ⟨⟨l,n,hl,hn,hx⟩,hD⟩
  by_cases hs : l+n ≤ 1
  · exact hx ▸ triangle_subset_fan hl hn hs
  apply spindle_subset_fan
  intro z haz hbz
  have hl1 := radial_coeff_le hn hD ha haPos hba hx
  have hn1 := radial_coeff_le hl hD hb hbPos hab (hx.trans (add_comm ..))
  let D := 1+k+m
  have hden : 0 < D := by dsimp [D]; linarith
  let s := (l*(1+m)+k*(1-n))/D
  let t := (n*(1+k)+m*(1-l))/D
  have hs' : 0 ≤ s := div_nonneg (by positivity [sub_nonneg.mpr hn1]) hden.le
  have ht' : 0 ≤ t := div_nonneg (by positivity [sub_nonneg.mpr hl1]) hden.le
  have hst : 1 ≤ s+t := by dsimp [s,t]; rw [← add_div,le_div_iff₀ hden]; dsimp [D]; linarith
  apply disk_sector ha hb haz hbz hD hs' ht' hst
  have hsc : l+k = (1+k)*s + k*t := by dsimp [s,t]; field_simp; dsimp [D]; ring
  have htc : n+m = m*s + (1+m)*t := by dsimp [s,t]; field_simp; dsimp [D]; ring
  calc
    x-c = (l+k) • a + (n+m) • b := by rw [hx,hc]; module
    _ = _ := by rw [hsc,htc,hc]; module

def chordSq (R r : ℝ) : ℝ := R^2 + r^2 - R*r

noncomputable def arcOffset (R r : ℝ) : ℝ := Real.sqrt ((1-chordSq R r/4)/(3*chordSq R r))

noncomputable def arcCenter (R r : ℝ) (e f : Plane) : Plane :=
  point e f (R/2-arcOffset R r*(2*r-R)) (r/2-arcOffset R r*(2*R-r))

private lemma offset_sign {x y d t : ℝ} (hd : 0 < d) (ht : 0 ≤ t) (hx : 0 ≤ x)
    (hbound : d ≤ 2*y-x) (hD : d = chordSq x y) (ht2 : 3*d*t^2 = 1-d/4) :
    x/2 ≤ t*(2*y-x) := by
  have hpos : 0 ≤ 2*y-x := hd.le.trans hbound
  apply (sq_le_sq₀ (by positivity) (mul_nonneg ht hpos)).mp
  apply (mul_le_mul_iff_right₀ (show 0 < 12*d by positivity)).mp
  calc
    12*d*(x/2)^2 = 3*d*x^2 := by ring
    _ ≤ 3*d*x^2 + 4*((2*y-x)-d)*((2*y-x)+d) := by nlinarith only [mul_nonneg (sub_nonneg.mpr hbound) (add_nonneg hpos hd.le)]
    _ = (4-d)*(2*y-x)^2 := by rw [hD]; dsimp [chordSq]; ring
    _ = 12*d*(t*(2*y-x))^2 := by linear_combination (norm := ring) -4*(2*y-x)^2*ht2

theorem arc_center_geometry {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2)
    {e f : Plane} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 1/2) :
    let R := 1-r
    let c := arcCenter R r e f
    dist (R • e) c = 1 ∧ dist (r • f) c = 1 ∧
      ∃ k m : ℝ, 0 ≤ k ∧ 0 ≤ m ∧ c = point e f (-k) (-m) := by
  let R := 1-r
  let d := chordSq R r
  let t := arcOffset R r
  have hr := minRadius_pos.trans_le hlo
  have hR : 0 < R := by dsimp [R]; linarith
  have hsum : R+r=1 := by dsimp [R]; ring
  have hd : 0 < d := by dsimp [d,chordSq]; nlinarith only [sq_nonneg (R-r),mul_pos hR hr]
  have hd1 : d ≤ 1 := by dsimp [d,chordSq,R]; nlinarith [mul_nonneg hr.le hR.le,show r*(1-r) ≥ 0 from mul_nonneg hr.le hR.le]
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : 3*d*t^2 = 1-d/4 := by
    have heq : t^2 = (1-d/4)/(3*d) := Real.sq_sqrt (div_nonneg (by linarith) (by positivity))
    rw [heq]; field_simp
  have hRs : R^2 ≤ 1/3 := by
    have hR' : R ≤ 1/Real.sqrt 3 := by dsimp [R]; linarith
    calc R^2 ≤ (1/Real.sqrt 3)^2 := (sq_le_sq₀ hR.le (by positivity)).mpr hR'
         _ = _ := by norm_num [div_pow,Real.sq_sqrt]
  have hrs : r^2 ≤ 1/3 := by nlinarith only [(sq_le_sq₀ hr.le (by norm_num : 0 ≤ (1/2:ℝ))).mpr hhi]
  have hk := offset_sign hd ht hR.le (show d ≤ 2*r-R by dsimp [d,chordSq,R] at *; nlinarith only [hRs]) rfl ht2
  have hm := offset_sign hd ht hr.le (show d ≤ 2*R-r by dsimp [d,chordSq,R]; nlinarith only [hrs])
    (show d=chordSq r R by dsimp [d,chordSq]; ring) ht2
  change dist (R • e) _ = 1 ∧ dist (r • f) _ = 1 ∧ _
  let k := t*(2*r-R)-R/2
  let m := t*(2*R-r)-r/2
  have hc : arcCenter R r e f = point e f (-k) (-m) := by dsimp [arcCenter,k,m,t]; congr 1 <;> ring
  have hdist (x y : ℝ) : dist (point e f x y) (arcCenter R r e f)^2 =
      (x+k)^2 + (y+m)^2 + (x+k)*(y+m) := by
    rw [hc,dist_eq_norm,point_sub,← real_inner_self_eq_norm_sq,inner_point he hf hef]; ring
  have hnorm (x y : ℝ) (h : (x+k)^2+(y+m)^2+(x+k)*(y+m) = d/4+3*d*t^2) :
      dist (point e f x y) (arcCenter R r e f) = 1 := by nlinarith only [hdist x y,h,ht2,dist_nonneg (x := point e f x y) (y := arcCenter R r e f)]
  refine ⟨?_,?_,k,m,sub_nonneg.mpr hk,sub_nonneg.mpr hm,hc⟩
  · convert hnorm R 0 (by dsimp [k,m,d,chordSq]; ring) using 2; simp [point]
  · convert hnorm 0 r (by dsimp [k,m,d,chordSq]; ring) using 2; simp [point]

private theorem tangent_side {a b n : Plane} (hn : ‖n‖ = 1) (ha : inner ℝ a n = 0)
    (hb : ‖b-a‖^2 ≤ 2*inner ℝ b n) : radialFan a b ⊆ {x | 0 ≤ inner ℝ x n} := by
  apply convexHull_min _ (convex_halfSpace_ge ⟨fun _ _ => inner_add_left ..,fun _ _ => real_inner_smul_left ..⟩ _)
  apply insert_subset (by simp)
  intro x hx
  let z := a+n
  have haz : a ∈ closedBall z 1 := by simp [z,mem_closedBall,dist_eq_norm,hn]
  have hbz : b ∈ closedBall z 1 := by
    have he := norm_sub_square (b-a) n
    rw [inner_sub_left,ha,hn] at he
    change dist b (a+n) ≤ 1
    rw [dist_eq_norm, ← sub_sub]
    nlinarith only [he,hb,sq_nonneg (‖b-a-n‖-1)]
  have h := hx z haz hbz
  have hdist : ‖z-x‖ ≤ 1 := by rw [← dist_eq_norm,dist_comm]; exact h
  have hinner := real_inner_le_norm (z-x) n
  rw [hn,mul_one,inner_sub_left,show z=a+n from rfl,inner_add_left,ha,real_inner_self_eq_norm_sq,hn] at hinner
  change 0 ≤ inner ℝ x n
  linarith

private theorem every_point {e f : Plane} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 1/2) (x : Plane) :
    ∃ s t, x = point e f s t := by
  have hind : LinearIndependent ℝ ![e,f] := by
    rw [linearIndependent_fin2]
    change f ≠ 0 ∧ ∀ s : ℝ, s • f ≠ e
    refine ⟨fun h => by simp [h] at hf,fun s hs => ?_⟩
    have h₁ : inner ℝ (s • f) f = inner ℝ e f := congrArg (fun z => inner ℝ z f) hs
    have h₂ : inner ℝ (s • f) e = inner ℝ e e := congrArg (fun z => inner ℝ z e) hs
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hf,hef] at h₁
    have hfe : inner ℝ f e = 1/2 := (real_inner_comm ..).trans hef
    rw [real_inner_smul_left,hfe,real_inner_self_eq_norm_sq,he] at h₂
    linarith
  have hsp := hind.span_eq_top_of_card_eq_finrank (by simp [finrank_euclideanSpace])
  rw [Matrix.range_cons_cons_empty] at hsp
  obtain ⟨s,t,h⟩ := Submodule.mem_span_pair.mp (show x ∈ Submodule.span ℝ {e,f} from hsp ▸ Submodule.mem_top)
  exact ⟨s,t,h.symm⟩

private theorem fan_sign {e f : Plane} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 1/2)
    {R r s t : ℝ} (hr : 0 ≤ r) (hd : chordSq R r ≤ r) (hx : point e f s t ∈ radialFan (R • e) (r • f)) : 0 ≤ t := by
  let q := 1/Real.sqrt 3
  let n := point e f (-q) (2*q)
  have hq : 0 < q := by dsimp [q]; positivity
  have hq2 : q^2 = 1/3 := by dsimp [q]; norm_num [div_pow, Real.sq_sqrt]
  have hq1 : 1 ≤ 3*q := by nlinarith only [hq,hq2,sq_nonneg (q-1)]
  have hn : ‖n‖ = 1 := by
    have hh := inner_point he hf hef (-q) (2*q) (-q) (2*q)
    rw [real_inner_self_eq_norm_sq] at hh
    nlinarith only [hh,hq2,norm_nonneg n]
  have hi (a b : ℝ) : inner ℝ (point e f a b) n = 3*q*b/2 := by
    rw [show n=point e f (-q) (2*q) from rfl,inner_point he hf hef]; ring
  have h0 : inner ℝ (R • e) n = 0 := by simpa [point] using hi R 0
  have hz : inner ℝ (r • f) n = 3*q*r/2 := by simpa [point] using hi 0 r
  have hd2 : ‖r • f - R • e‖^2 = chordSq R r := by
    have h := inner_point he hf hef (-R) r (-R) r
    rw [real_inner_self_eq_norm_sq] at h
    rw [show r • f - R • e = point e f (-R) r by dsimp [point]; module,h]
    dsimp [chordSq]; ring
  have hh := tangent_side hn h0 (show ‖r • f - R • e‖^2 ≤ 2*inner ℝ (r • f) n by
    rw [hd2,hz]; nlinarith only [hd,mul_le_mul_of_nonneg_right hq1 hr]) hx
  change 0 ≤ inner ℝ (point e f s t) n at hh
  rw [hi] at hh
  by_contra! ht
  nlinarith only [hh,mul_neg_of_pos_of_neg hq ht]

private theorem fan_swap (a b : Plane) : radialFan a b = radialFan b a := by
  have hs : spindle a b = spindle b a := Set.ext fun _ => ⟨fun h z hb ha => h z ha hb,fun h z ha hb => h z hb ha⟩
  rw [radialFan,radialFan,hs]

theorem fan_subset_wedge {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2) {e f : Plane}
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 1/2) : radialFan ((1-r) • e) (r • f) ⊆ wedge ((1-r) • e) (r • f) := by
  let R := 1-r
  have hr := minRadius_pos.trans_le hlo
  have hR : 0 < R := by dsimp [R]; linarith
  have hthird : 1/3 ≤ r := by
    have hs : 0 < Real.sqrt 3 := by positivity
    have hs' : 1/Real.sqrt 3 ≤ 2/3 := (div_le_iff₀ hs).mpr (by nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ)),Real.sqrt_nonneg 3])
    linarith
  have hd : chordSq R r ≤ r := by dsimp [chordSq,R]; nlinarith only [mul_nonneg (show 0 ≤ 3*r-1 by linarith) hR.le]
  have hd' : chordSq r R ≤ R := by dsimp [chordSq,R] at hd ⊢; linarith
  rintro x hx
  obtain ⟨s,t,hx'⟩ := every_point he hf hef x
  have ht := fan_sign he hf hef hr.le hd (hx' ▸ hx)
  have hs : 0 ≤ s := by
    apply fan_sign hf he ((real_inner_comm ..).trans hef) hR.le hd' (s := t)
    simpa only [fan_swap (r • f) (R • e),point,add_comm (t • f) (s • e)] using (show point e f s t ∈ radialFan (R • e) (r • f) from hx' ▸ hx)
  refine ⟨s/R,t/r,by positivity,by positivity,?_⟩
  rw [smul_smul,smul_smul,div_mul_cancel₀ _ hR.ne',div_mul_cancel₀ _ hr.ne']
  exact hx'

theorem fan_eq_sector {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2) {e f : Plane}
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 1/2) :
    let R := 1-r
    let c := arcCenter R r e f
    (0:Plane) ∈ ball c 1 ∧ radialFan (R • e) (r • f) = wedge (R • e) (r • f) ∩ closedBall c 1 := by
  let R := 1-r
  let c := arcCenter R r e f
  have hr := minRadius_pos.trans_le hlo
  have hR : 0 < R := by dsimp [R]; linarith
  obtain ⟨ha,hb,k,m,hk,hm,hc⟩ := arc_center_geometry hlo hhi he hf hef
  have hfe : inner ℝ f e = 1/2 := (real_inner_comm ..).trans hef
  have hec : inner ℝ e c = -k-m/2 := by
    rw [show c=point e f (-k) (-m) from hc]; simp [point,inner_add_right,real_inner_smul_right,he,hef]; ring
  have hfc : inner ℝ f c = -m-k/2 := by
    rw [show c=point e f (-k) (-m) from hc]; simp [point,inner_add_right,real_inner_smul_right,hf,hfe]; ring
  have hza : inner ℝ (R • e) c ≤ 0 := by rw [real_inner_smul_left,hec]; exact mul_nonpos_of_nonneg_of_nonpos hR.le (by linarith)
  have hzb : inner ℝ (r • f) c ≤ 0 := by rw [real_inner_smul_left,hfc]; exact mul_nonpos_of_nonneg_of_nonpos hr.le (by linarith)
  have h0 : (0:Plane) ∈ ball c 1 := by
    have hh := norm_sub_square (R • e) c
    rw [← dist_eq_norm,show dist (R • e) c = 1 from ha,norm_smul_of_nonneg hR.le,he,mul_one] at hh
    rw [mem_ball,dist_zero_left]
    nlinarith only [hh,hza,sq_pos_of_pos hR,sq_nonneg (‖c‖-1)]
  refine ⟨h0,Subset.antisymm (subset_inter (fan_subset_wedge hlo hhi he hf hef)
    (fan_subset_disk (ball_subset_closedBall h0) (mem_closedBall.mpr ha.le) (mem_closedBall.mpr hb.le))) ?_⟩
  have hc' : c = -(k/R) • (R • e) + -(m/r) • (r • f) := by
    rw [show c=point e f (-k) (-m) from hc,smul_smul,smul_smul,neg_mul,neg_mul,div_mul_cancel₀ _ hR.ne',div_mul_cancel₀ _ hr.ne']; rfl
  apply wedge_disk_subset_fan (div_nonneg hk hR.le) (div_nonneg hm hr.le) hc' ha hb
  · rw [inner_sub_right,real_inner_self_eq_norm_sq,norm_smul_of_nonneg hR.le,he]; nlinarith only [hza,sq_pos_of_pos hR]
  · rw [inner_sub_right,real_inner_smul_left,real_inner_smul_right,hef]
    nlinarith only [hza,mul_pos hR hr,show inner ℝ (R • e) c = R*inner ℝ e c from real_inner_smul_left ..]
  · rw [inner_sub_right,real_inner_self_eq_norm_sq,norm_smul_of_nonneg hr.le,hf]; nlinarith only [hzb,sq_pos_of_pos hr]
  · rw [inner_sub_right,real_inner_smul_left,real_inner_smul_right,hfe]
    nlinarith only [hzb,mul_pos hR hr,show inner ℝ (r • f) c = r*inner ℝ f c from real_inner_smul_left ..]

abbrev Side := {ij : Fin 3 × Fin 3 // ij.1 ≠ ij.2}

noncomputable def sideCenter (r : ℝ) (u : Fin 3 → Plane) (s : Side) : Plane :=
  arcCenter (1-r) r (u s.val.1) (-u s.val.2)

def sideWedge (r : ℝ) (u : Fin 3 → Plane) (s : Side) : Set Plane :=
  wedge ((1-r) • u s.val.1) ((-r) • u s.val.2)

private theorem side_angle {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) (s : Side) :
    inner ℝ (u s.val.1) (-u s.val.2) = 1/2 := by rw [inner_neg_right,frame_inner hu s.property]; ring

theorem side_sector {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) (s : Side) : (0:Plane) ∈ ball (sideCenter r u s) 1 ∧
    radialFan ((1-r) • u s.val.1) ((-r) • u s.val.2) = sideWedge r u s ∩ closedBall (sideCenter r u s) 1 := by
  simpa [sideCenter,sideWedge,neg_smul] using fan_eq_sector hlo hhi (hu.1 s.val.1)
    (show ‖-u s.val.2‖=1 by simp [hu.1]) (side_angle hu s)

private theorem farther_vertex {e f a b c : Plane} {k m t : ℝ} (hk : 0 ≤ k) (hm : 0 ≤ m) (ht : 0 ≤ t)
    (hc : c = point e f (-k) (-m)) (hz : ‖a‖=‖b‖) (he : inner ℝ a e ≤ inner ℝ b e)
    (hf : inner ℝ a f ≤ inner ℝ b f) : dist (t • a) c ≤ dist (t • b) c := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  simp only [dist_eq_norm,norm_sub_square,norm_smul_of_nonneg ht,hz,real_inner_smul_left]
  have h : inner ℝ b c ≤ inner ℝ a c := by
    simp only [hc,point,inner_add_right,real_inner_smul_right]
    nlinarith only [mul_le_mul_of_nonneg_left he hk,mul_le_mul_of_nonneg_left hf hm]
  linarith only [mul_le_mul_of_nonneg_left h ht]

theorem all_vertices_mem {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) (s : Side) (k : Fin 3) :
    (1-r) • u k ∈ closedBall (sideCenter r u s) 1 ∧ (-r) • u k ∈ closedBall (sideCenter r u s) 1 := by
  let i := s.val.1
  let j := s.val.2
  have hr := minRadius_pos.trans_le hlo
  have hR : 0 ≤ 1-r := by linarith
  have hii (l : Fin 3) : inner ℝ (u l) (u l) = 1 := by rw [real_inner_self_eq_norm_sq,hu.1]; norm_num
  have hmax (i j : Fin 3) : inner ℝ (u i) (u j) ≤ 1 := by simpa [hu.1] using real_inner_le_norm (u i) (u j)
  have hmin (i j : Fin 3) : -(1/2) ≤ inner ℝ (u i) (u j) := by
    by_cases h : i=j
    · rw [h,hii]; norm_num
    · exact (frame_inner hu h).ge
  obtain ⟨ha,hb,a,b,hka,hmb,hc⟩ := arc_center_geometry hlo hhi (hu.1 i) (show ‖-u j‖=1 by simp [hu.1]) (side_angle hu s)
  constructor
  · apply mem_closedBall.mpr
    exact (farther_vertex hka hmb hR hc ((hu.1 k).trans (hu.1 i).symm) (by rw [hii]; exact hmax ..)
      (by rw [side_angle hu s,inner_neg_right]; linarith [hmin k j])).trans ha.le
  · rw [neg_smul,← smul_neg]
    apply mem_closedBall.mpr
    apply (farther_vertex hka hmb hr.le hc (by simp [hu.1] : ‖-u k‖ = ‖-u j‖) ?_ ?_).trans hb.le
    · rw [inner_neg_left,inner_neg_left,frame_inner hu s.property.symm]; linarith [hmin k i]
    · rw [inner_neg_neg,inner_neg_neg,hii]; exact hmax ..

theorem hexagon_eq_disks {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) : circularHexagon r u = ⋂ s : Side, closedBall (sideCenter r u s) 1 := by
  apply Subset.antisymm
  · rintro x ⟨i,j,_,hx⟩
    apply mem_iInter.mpr
    intro s
    exact fan_subset_disk (ball_subset_closedBall (side_sector hlo hhi hu s).1)
      (all_vertices_mem hlo hhi hu s i).1 (all_vertices_mem hlo hhi hu s j).2 hx
  · intro x hx
    obtain ⟨i,j,l,n,hij,hl,hn,h⟩ := frame_wedge_cover hu x
    let s : Side := ⟨(i,j),hij⟩
    refine ⟨i,j,hij,?_⟩
    rw [show radialFan ((1-r) • u i) ((-r) • u j) = _ from (side_sector hlo hhi hu s).2]
    refine ⟨?_,mem_iInter.mp hx s⟩
    have hr := minRadius_pos.trans_le hlo
    have hR : 0 < 1-r := by linarith
    refine ⟨l/(1-r),n/r,by positivity,by positivity,?_⟩
    change x = _ • ((1-r) • u i) + _ • ((-r) • u j)
    rw [smul_smul,smul_smul,div_mul_cancel₀ _ hR.ne',mul_neg,div_mul_cancel₀ _ hr.ne',neg_smul]
    simpa [sub_eq_add_neg] using h

theorem convex_hexagon {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) : Convex ℝ (circularHexagon r u) := by
  rw [hexagon_eq_disks hlo hhi hu]; exact convex_iInter fun _ => convex_closedBall ..

open Filter

open scoped Topology

noncomputable def sideArc (r : ℝ) (u : Fin 3 → Plane) (s : Side) : Set Plane :=
  sideWedge r u s ∩ sphere (sideCenter r u s) 1

theorem hexagon_interior_eq_balls {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) : interior (circularHexagon r u) = ⋂ s : Side, ball (sideCenter r u s) 1 := by
  rw [hexagon_eq_disks hlo hhi hu,interior_iInter_of_finite]; simp only [interior_closedBall']

private theorem wedge_smul {a b x : Plane} (hx : x ∈ wedge a b) {t : ℝ} (ht : 0 ≤ t) : t • x ∈ wedge a b := by
  obtain ⟨l,n,hl,hn,h⟩ := hx
  exact ⟨t*l,t*n,mul_nonneg ht hl,mul_nonneg ht hn,by rw [h,smul_add,smul_smul,smul_smul]⟩

theorem side_open_disk_mem_interior {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) {s : Side} {x : Plane} (hx : x ∈ sideWedge r u s)
    (hd : x ∈ ball (sideCenter r u s) 1) : x ∈ interior (circularHexagon r u) := by
  have h0 : (0:Plane) ∈ interior (circularHexagon r u) := by
    rw [hexagon_interior_eq_balls hlo hhi hu]; exact mem_iInter.mpr fun j => (side_sector hlo hhi hu j).1
  have he : ∀ᶠ t : ℝ in 𝓝[>] 1, t • x ∈ ball (sideCenter r u s) 1 := by
    have hc : Continuous (fun t : ℝ => t • x) := by fun_prop
    exact (hc.continuousAt (x := 1)).continuousWithinAt.tendsto (isOpen_ball.mem_nhds (by simpa using hd))
  obtain ⟨t,hd',ht⟩ := (he.and self_mem_nhdsWithin).exists
  change 1 < t at ht
  have ht0 : 0 < t := by linarith
  have htx : t • x ∈ circularHexagon r u := by
    refine ⟨s.val.1,s.val.2,s.property,?_⟩
    rw [(side_sector hlo hhi hu s).2]
    exact ⟨wedge_smul hx ht0.le,ball_subset_closedBall hd'⟩
  have := (convex_hexagon hlo hhi hu).combo_interior_self_mem_interior h0 htx
    (show 0 < 1-t⁻¹ by simpa using inv_lt_one_of_one_lt₀ ht) (inv_nonneg.mpr ht0.le) (by ring)
  simpa [smul_smul,ht0.ne'] using this

theorem frontier_hexagon {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) : frontier (circularHexagon r u) = ⋃ s : Side, sideArc r u s := by
  have hcl : IsClosed (circularHexagon r u) := by rw [hexagon_eq_disks hlo hhi hu]; exact isClosed_iInter fun _ => isClosed_closedBall
  ext x
  rw [hcl.frontier_eq,Set.mem_sdiff,mem_iUnion]
  constructor
  · rintro ⟨⟨i,j,hij,hx⟩,hxi⟩
    let s : Side := ⟨(i,j),hij⟩
    have hx' : x ∈ sideWedge r u s ∩ closedBall (sideCenter r u s) 1 := (side_sector hlo hhi hu s).2 ▸ hx
    refine ⟨s,hx'.1,?_⟩
    apply le_antisymm (mem_closedBall.mp hx'.2)
    exact not_lt.mp (fun hd => hxi (side_open_disk_mem_interior hlo hhi hu hx'.1 hd))
  · rintro ⟨s,hw,hd⟩
    constructor
    · refine ⟨s.val.1,s.val.2,s.property,?_⟩
      rw [(side_sector hlo hhi hu s).2]; exact ⟨hw,mem_closedBall.mpr (mem_sphere.mp hd).le⟩
    · rw [hexagon_interior_eq_balls hlo hhi hu]
      intro hi
      exact (mem_sphere.mp hd).not_lt (mem_iInter.mp hi s)

end BlaschkeLebesgue.CircularSectors

end

section

open Set Metric OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.Caps BlaschkeLebesgue.H2Endpoints BlaschkeLebesgue.CircularHexagons BlaschkeLebesgue.CircularSectors

namespace BlaschkeLebesgue.CircleReflection

noncomputable def bisect (a b : Plane) : Plane ≃ᵃⁱ[ℝ] Plane :=
  (((AffineIsometryEquiv.vaddConst (𝕜 := ℝ) a).symm.trans (ℝ ∙ (b-a))ᗮ.reflection.toAffineIsometryEquiv).trans
    (AffineIsometryEquiv.vaddConst (𝕜 := ℝ) b))

theorem bisect_apply (a b x : Plane) : bisect a b x = (ℝ ∙ (b-a))ᗮ.reflection (x-a) + b := rfl

@[simp] theorem bisect_left (a b : Plane) : bisect a b a = b := by simp [bisect_apply]

@[simp] theorem bisect_right (a b : Plane) : bisect a b b = a := by
  rw [bisect_apply,Submodule.reflection_orthogonalComplement_singleton_eq_neg]; abel

theorem bisect_fixed {a b x : Plane} (h : dist x a = dist x b) : bisect a b x = x := by
  have hh := Submodule.reflection_sub (show ‖x-a‖ = ‖x-b‖ by simpa [dist_eq_norm] using h)
  rw [sub_sub_sub_cancel_left] at hh
  rw [bisect_apply,hh,sub_add_cancel]

theorem bisect_involutive (a b : Plane) : Function.Involutive (bisect a b) := by
  let f := (ℝ ∙ (b-a))ᗮ.reflection
  intro x
  rw [bisect_apply,bisect_apply]
  change f (f (x-a) + b - a) + b = x
  rw [add_sub_assoc,map_add,show f (f (x-a)) = x-a from Submodule.reflection_reflection _ _,
    show f (b-a) = -(b-a) from Submodule.reflection_orthogonalComplement_singleton_eq_neg _]
  abel

private theorem spindle_convex (a b : Plane) : Convex ℝ (spindle a b) := by
  intro x hx y hy s t hs ht hst z hz hz'
  exact convex_closedBall z 1 (hx z hz hz') (hy z hz hz') hs ht hst

theorem spindle_on_boundary {a b c x : Plane} (h0 : (0:Plane) ∈ ball c 1) (ha : a ∈ closedBall c 1)
    (hb : b ∈ closedBall c 1) (hx : x ∈ radialFan a b) (hd : x ∈ sphere c 1) : x ∈ spindle a b := by
  have hne : (spindle a b).Nonempty := ⟨a,fun _ h _ => h⟩
  rw [radialFan,convexHull_insert hne,(spindle_convex a b).convexHull_eq,convexJoin_singleton_left] at hx
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp hx
  obtain ⟨l,n,hl,hn,hs,hx'⟩ := hxy
  rcases hl.eq_or_lt with h | h
  · subst l
    have hn1 : n=1 := by linarith
    have hyx : y=x := by simpa [hn1] using hx'
    exact hyx ▸ hy
  · have hit := (convex_closedBall c 1).combo_interior_self_mem_interior
      (ball_subset_interior_closedBall h0) (hy c ha hb) h hn hs
    rw [hx',interior_closedBall'] at hit
    exact False.elim ((mem_sphere.mp hd).not_lt hit)

private theorem side_distances {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) (s : Side) :
    dist ((1-r) • u s.val.1) (sideCenter r u s) = 1 ∧ dist ((-r) • u s.val.2) (sideCenter r u s) = 1 := by
  have hf : ‖-u s.val.2‖=1 := by simp [hu.1]
  have hij : inner ℝ (u s.val.1) (-u s.val.2) = 1/2 := by rw [inner_neg_right,frame_inner hu s.property]; ring
  obtain ⟨ha,hb,_⟩ := arc_center_geometry hlo hhi (hu.1 s.val.1) hf hij
  exact ⟨ha,by simpa [sideCenter,neg_smul] using hb⟩

theorem sideArc_eq_spindle {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) (s : Side) :
    sideArc r u s = spindle ((1-r) • u s.val.1) ((-r) • u s.val.2) ∩ sphere (sideCenter r u s) 1 := by
  have ⟨ha,hb⟩ := side_distances hlo hhi hu s
  have ⟨h0,hf⟩ := side_sector hlo hhi hu s
  ext x
  constructor
  · rintro ⟨hw,hd⟩
    exact ⟨spindle_on_boundary h0 (mem_closedBall.mpr ha.le) (mem_closedBall.mpr hb.le)
      (hf.symm ▸ ⟨hw,mem_closedBall.mpr (mem_sphere.mp hd).le⟩) hd,hd⟩
  · rintro ⟨hx,hd⟩
    exact ⟨(show x ∈ sideWedge r u s ∩ _ from hf ▸ spindle_subset_fan _ _ hx).1,hd⟩

private theorem bisect_spindle {a b x : Plane} (hx : x ∈ spindle a b) : bisect a b x ∈ spindle a b := by
  let e := bisect a b
  intro z ha hb
  obtain ⟨z,rfl⟩ := e.surjective z
  change dist (e x) (e z) ≤ 1
  rw [e.dist_map]
  apply hx z
  · change dist b (e z) ≤ 1 at hb
    rwa [show b=e a from (bisect_left ..).symm,e.dist_map] at hb
  · change dist a (e z) ≤ 1 at ha
    rwa [show a=e b from (bisect_right ..).symm,e.dist_map] at ha

noncomputable def axisPoint (r : ℝ) (e : Plane) : Plane := ((1-2*r)/(2-3*r)) • e

theorem axisPoint_geometry {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2)
    {e f : Plane} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 1/2) :
    let R := 1-r
    axisPoint r e ∈ segment ℝ 0 (R • e) ∧ dist (axisPoint r e) (R • e) = dist (axisPoint r e) (r • f) := by
  let q := (1-2*r)/(2-3*r)
  let R := 1-r
  have hr := minRadius_pos.trans_le hlo
  have hR : 0 < R := by dsimp [R]; linarith
  have hd : 0 < 2-3*r := by linarith
  have hq : 0 ≤ q := div_nonneg (by linarith) hd.le
  have heq : q*(2-3*r) = 1-2*r := div_mul_cancel₀ _ hd.ne'
  have hqR : q ≤ R := by
    dsimp [q]; apply (div_le_iff₀ hd).mpr
    dsimp [R]; nlinarith only [sq_nonneg (r-1/2)]
  constructor
  · refine ⟨1-q/R,q/R,sub_nonneg.mpr ((div_le_one hR).mpr hqR),by positivity,by ring,?_⟩
    change (1-q/R) • (0:Plane) + (q/R) • (R • e) = q • e
    simp only [smul_zero,zero_add,smul_smul,div_mul_cancel₀ _ hR.ne']
  · apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    change dist (q • e) (R • e) ^ 2 = dist (q • e) (r • f)^2
    simp only [dist_eq_norm,norm_sub_square,norm_smul_of_nonneg hR.le,norm_smul_of_nonneg hr.le,
      norm_smul_of_nonneg hq,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,he,hf,hef]
    dsimp [R]; nlinarith only [heq]

theorem side_reflection {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) (s : Side) :
    let a := (1-r) • u s.val.1
    let b := (-r) • u s.val.2
    let Q := axisPoint r (u s.val.1)
    let E := bisect a b
    E a = b ∧ E b = a ∧ E Q = Q ∧ E (sideCenter r u s) = sideCenter r u s ∧
      E '' sideArc r u s = sideArc r u s ∧ E '' segment ℝ Q b = segment ℝ Q a := by
  let a := (1-r) • u s.val.1
  let b := (-r) • u s.val.2
  let Q := axisPoint r (u s.val.1)
  let E := bisect a b
  change E a = b ∧ E b = a ∧ E Q = Q ∧ E (sideCenter r u s) = _ ∧ E '' _ = _ ∧ E '' _ = _
  have hfix : E Q = Q := by
    apply bisect_fixed
    have hij : inner ℝ (u s.val.1) (-u s.val.2) = 1/2 := by rw [inner_neg_right,frame_inner hu s.property]; ring
    simpa [a,b,Q,neg_smul] using (axisPoint_geometry hlo hhi (hu.1 s.val.1) (by simp [hu.1]) hij).2
  obtain ⟨h1,h2⟩ := side_distances hlo hhi hu s
  have hcenter : E (sideCenter r u s) = sideCenter r u s := by apply bisect_fixed; rw [dist_comm _ a,dist_comm _ b]; exact h1.trans h2.symm
  refine ⟨bisect_left ..,bisect_right ..,hfix,hcenter,?_,?_⟩
  · rw [sideArc_eq_spindle hlo hhi hu s]
    have hm {x : Plane} (hx : x ∈ spindle a b ∩ sphere (sideCenter r u s) 1) : E x ∈ spindle a b ∩ sphere (sideCenter r u s) 1 := by
      refine ⟨bisect_spindle hx.1,?_⟩
      rw [mem_sphere,← hcenter,E.dist_map]; exact hx.2
    ext x
    exact ⟨fun ⟨y,hy,hyx⟩ => hyx ▸ hm hy,fun hx => ⟨E x,hm hx,bisect_involutive a b x⟩⟩
  · calc
      E '' segment ℝ Q b = segment ℝ (E Q) (E b) := image_segment ℝ E.toAffineEquiv.toAffineMap _ _
      _ = _ := by rw [hfix,show E b = a from bisect_right ..]

def halfArc (S : Set Plane) (a b : Plane) : Set Plane := {x ∈ S | dist x a ≤ dist x b}

noncomputable def arcMidpoint (a b c : Plane) : Plane :=
  AffineMap.lineMap c (midpoint ℝ a b) ‖midpoint ℝ a b-c‖⁻¹

theorem arcMidpoint_geometry {a b c : Plane} (ha : dist a c = 1) (hb : dist b c = 1) (hd : dist a b < 2) :
    let m := arcMidpoint a b c
    m ∈ spindle a b ∧ m ∈ sphere c 1 ∧ dist m a = dist m b ∧ bisect a b m = m := by
  let d := midpoint ℝ a b
  let t := ‖d-c‖⁻¹
  have hn : d ≠ c := by
    intro h
    have he : dist a d = 1 := by rw [h,ha]
    dsimp [d] at he
    rw [dist_left_midpoint] at he
    norm_num at he
    linarith
  have ht0 : 0 < ‖d-c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have hM : arcMidpoint a b c-c = t • (d-c) := by
    dsimp only [arcMidpoint,t,d]; rw [AffineMap.lineMap_apply]; simp
  have hunit : dist (arcMidpoint a b c) c = 1 := by
    rw [dist_eq_norm,hM,norm_smul_of_nonneg (inv_nonneg.mpr ht0.le)]; exact inv_mul_cancel₀ ht0.ne'
  have hm : arcMidpoint a b c ∈ spindle a b := by
    apply arc_mem_spindle ha hb hunit (show 0 ≤ t/2 by dsimp [t]; positivity) (show 0 ≤ t/2 by dsimp [t]; positivity)
    rw [hM,show d=(1/2:ℝ) • (a+b) by dsimp [d]; rw [midpoint_eq_smul_add]; norm_num]; module
  have hc : bisect a b c=c := bisect_fixed (by rw [dist_comm c a,dist_comm c b,ha,hb])
  have hdm : bisect a b d=d := by apply bisect_fixed; simp [d,dist_midpoint_left,dist_midpoint_right]
  have hfix : bisect a b (arcMidpoint a b c) = arcMidpoint a b c := by
    change (bisect a b).toAffineEquiv.toAffineMap (AffineMap.lineMap c d t) = AffineMap.lineMap c d t
    rw [AffineMap.apply_lineMap]; rw [show (bisect a b).toAffineEquiv.toAffineMap c = c from hc, show (bisect a b).toAffineEquiv.toAffineMap d = d from hdm]
  refine ⟨hm,hunit,?_,hfix⟩
  calc
    dist (arcMidpoint a b c) a = dist (bisect a b (arcMidpoint a b c)) (bisect a b a) := ((bisect a b).dist_map _ _).symm
    _ = _ := by rw [hfix,bisect_left]

theorem side_midpoint {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) (s : Side) :
    let a := (1-r) • u s.val.1
    let b := (-r) • u s.val.2
    let m := arcMidpoint a b (sideCenter r u s)
    m ∈ halfArc (sideArc r u s) a b ∩ halfArc (sideArc r u s) b a ∧ bisect a b m = m := by
  let a := (1-r) • u s.val.1
  let b := (-r) • u s.val.2
  have h := dist_triangle a 0 b
  have hr := minRadius_pos.trans_le hlo
  have hR : 0 ≤ 1-r := by linarith
  simp [a,b,norm_smul,Real.norm_eq_abs,abs_of_nonneg hR,abs_of_nonneg hr.le,hu.1] at h
  have hh : dist a b ≤ 1 := by simpa [a,b,neg_smul] using h
  have ⟨ha,hb⟩ := side_distances hlo hhi hu s
  obtain ⟨hm,hd,he,hfix⟩ := arcMidpoint_geometry ha hb (by change dist a b < 2; linarith)
  rw [sideArc_eq_spindle hlo hhi hu s]
  exact ⟨⟨⟨⟨hm,hd⟩,he.le⟩,⟨⟨hm,hd⟩,he.ge⟩⟩,hfix⟩

end BlaschkeLebesgue.CircleReflection

end

section

open Set Metric Filter OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.Caps BlaschkeLebesgue.H2Endpoints BlaschkeLebesgue.CircularHexagons

open BlaschkeLebesgue.CircularSectors BlaschkeLebesgue.CircleReflection

open scoped Topology

namespace BlaschkeLebesgue.CircleSpeeds

private theorem orthogonal_coordinates {a b : Plane} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : inner ℝ b a = 0) (x : Plane) : ∃ s t : ℝ, x = s • a + t • b := by
  have hind : LinearIndependent ℝ ![a,b] := by
    rw [linearIndependent_fin2]
    change b ≠ 0 ∧ ∀ t : ℝ, t • b ≠ a
    refine ⟨hb,fun t h => ?_⟩
    have hh : inner ℝ (t • b) a = inner ℝ a a := congrArg (fun z => inner ℝ z a) h
    rw [real_inner_smul_left,hab,mul_zero,real_inner_self_eq_norm_sq] at hh
    exact (sq_pos_of_pos (norm_pos_iff.mpr ha)).ne hh
  have hsp := hind.span_eq_top_of_card_eq_finrank (by simp [finrank_euclideanSpace])
  rw [Matrix.range_cons_cons_empty] at hsp
  obtain ⟨s,t,h⟩ := Submodule.mem_span_pair.mp (show x ∈ Submodule.span ℝ {a,b} from hsp ▸ Submodule.mem_top)
  exact ⟨s,t,h.symm⟩

theorem paired_arc_normals {a b c x : Plane} (ha : dist a c = 1) (hb : dist b c = 1)
    (hab : 0 < dist a b) (hd : dist a b < 2) (hx : x ∈ spindle a b) (hcircle : dist x c = 1)
    (hnear : dist x b ≤ dist x a) :
    let P := (a-c)+(b-c)
    let D := (b-c)-(a-c)
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x-c = s • P + t • D ∧ bisect a b x-c = s • P - t • D := by
  let A := a-c
  let B := b-c
  let P := A+B
  let D := B-A
  let n := x-c
  let E := bisect a b
  have ha' : ‖A‖ = 1 := by simpa [A,dist_eq_norm] using ha
  have hb' : ‖B‖ = 1 := by simpa [B,dist_eq_norm] using hb
  have hx' : ‖n‖ = 1 := by simpa [n,dist_eq_norm] using hcircle
  have hD : D ≠ 0 := by
    have he : D = b-a := by dsimp [D,A,B]; abel
    rw [he]; exact sub_ne_zero.mpr (dist_pos.mp hab).symm
  have hP : P ≠ 0 := by
    intro h
    have he : a-b = (2:ℝ) • A := by have h' : A+B=0 := h; dsimp [A,B] at h' ⊢; rw [two_smul]; linear_combination (norm := abel) -h'
    rw [dist_eq_norm,he,norm_smul_of_nonneg (by norm_num),ha'] at hd; linarith
  have horth : inner ℝ D P = 0 := by
    simp only [D,P,inner_sub_left,inner_add_right,real_inner_self_eq_norm_sq,ha',hb']
    linarith only [real_inner_comm A B]
  have hxnP : 0 ≤ inner ℝ n P := by
    let z := a+b-c
    have haz : a ∈ closedBall z 1 := by rw [mem_closedBall,dist_eq_norm,show a-z = -B by dsimp [z,B]; abel,norm_neg,hb']
    have hbz : b ∈ closedBall z 1 := by rw [mem_closedBall,dist_eq_norm,show b-z = -A by dsimp [z,A]; abel,norm_neg,ha']
    have hnorm : ‖n-P‖ ≤ 1 := by rw [show n-P=x-z by dsimp [n,P,A,B,z]; abel,← dist_eq_norm]; exact hx z haz hbz
    have hs := norm_sub_square n P
    rw [hx'] at hs
    nlinarith only [hs,sq_nonneg ‖P‖,sq_le_sq' (by linarith [norm_nonneg (n-P)]) hnorm]
  have hxnD : 0 ≤ inner ℝ n D := by
    have h (y : Plane) : ‖n-(y-c)‖ = dist x y := by rw [show n-(y-c)=x-y by dsimp [n]; abel,dist_eq_norm]
    have h1 := norm_sub_square n A
    have h2 := norm_sub_square n B
    rw [show ‖n-A‖=dist x a from h a,ha'] at h1
    rw [show ‖n-B‖=dist x b from h b,hb'] at h2
    rw [show D=B-A from rfl,inner_sub_right]
    nlinarith only [h1,h2,(sq_le_sq₀ dist_nonneg dist_nonneg).mpr hnear]
  obtain ⟨s,t,hn⟩ := orthogonal_coordinates hP hD horth n
  have hs : 0 ≤ s := by
    rw [hn,inner_add_left,real_inner_smul_left,real_inner_smul_left,horth,real_inner_self_eq_norm_sq] at hxnP
    by_contra! hc; nlinarith only [hxnP,mul_neg_of_neg_of_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hP))]
  have ht : 0 ≤ t := by
    have ho : inner ℝ P D=0 := (real_inner_comm ..).trans horth
    rw [hn,inner_add_left,real_inner_smul_left,real_inner_smul_left,ho,real_inner_self_eq_norm_sq] at hxnD
    by_contra! hc; nlinarith only [hxnD,mul_neg_of_neg_of_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hD))]
  have hc : E c = c := bisect_fixed (by rw [dist_comm c a,dist_comm c b,ha,hb])
  have hL (w : Plane) : E.linearIsometryEquiv (w-c) = E w-c := by simpa only [vsub_eq_sub,hc] using E.map_vsub w c
  have hLA : E.linearIsometryEquiv A = B := by rw [show A=a-c from rfl,hL,show E a=b from bisect_left ..]
  have hLB : E.linearIsometryEquiv B = A := by rw [show B=b-c from rfl,hL,show E b=a from bisect_right ..]
  refine ⟨s,t,hs,ht,hn,?_⟩
  change E x-c = s • P - t • D
  have hLP : E.linearIsometryEquiv P=P := by
    calc E.linearIsometryEquiv P = E.linearIsometryEquiv A + E.linearIsometryEquiv B := E.linearIsometryEquiv.map_add A B
         _ = P := by rw [hLA,hLB]; exact add_comm ..
  have hLD : E.linearIsometryEquiv D = -D := by
    calc E.linearIsometryEquiv D = E.linearIsometryEquiv B - E.linearIsometryEquiv A := E.linearIsometryEquiv.map_sub B A
         _ = -D := by rw [hLA,hLB]; dsimp [D]; abel
  rw [← hL,show x-c=s • P+t • D from hn,map_add,map_smul,map_smul,hLP,hLD,smul_neg,sub_eq_add_neg]

theorem paired_speed_from_endpoints {a b c x w : Plane} (ha : dist a c = 1) (hb : dist b c = 1)
    (hab : 0 < dist a b) (hd : dist a b < 2) (hx : x ∈ spindle a b) (hcircle : dist x c = 1)
    (hnear : dist x b ≤ dist x a) (hsum : 0 ≤ inner ℝ w (a-c) + inner ℝ w (b-c))
    (horder : inner ℝ w (a-c) ≤ inner ℝ w (b-c)) :
    0 ≤ inner ℝ w (x-c) ∧ 0 ≤ inner ℝ w (x-c) + inner ℝ w (bisect a b x-c) := by
  obtain ⟨s,t,hs,ht,hx',hy'⟩ := paired_arc_normals ha hb hab hd hx hcircle hnear
  rw [hx',hy']
  simp only [inner_add_right,inner_sub_right,real_inner_smul_right]
  simp only [inner_sub_right] at hsum horder
  constructor <;> nlinarith only [mul_nonneg hs hsum,mul_nonneg ht (sub_nonneg.mpr horder)]

noncomputable def centerVelocity (r : ℝ) (e f : Plane) : Plane :=
  deriv (fun ρ => arcCenter (1-ρ) ρ e f) r

private theorem arcOffset_bounds {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    0 < (1-chordSq (1-r) r /4)/(3*chordSq (1-r) r) ∧ 1/2 ≤ arcOffset (1-r) r := by
  let d := chordSq (1-r) r
  have hd : 0 < d := by dsimp [d,chordSq]; nlinarith [sq_nonneg (r-1/2)]
  have hd1 : d ≤ 1 := by dsimp [d,chordSq]; nlinarith [mul_pos hr (sub_pos.mpr hr1)]
  have hpos : 0 < (1-d/4)/(3*d) := div_pos (by linarith) (by positivity)
  refine ⟨hpos,?_⟩
  change (1/2:ℝ) ≤ √((1-d/4)/(3*d))
  apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hpos.le,le_div_iff₀ (by positivity)]
  linarith

theorem arcCenter_hasDerivAt {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (e f : Plane) :
    HasDerivAt (fun ρ => arcCenter (1-ρ) ρ e f) (centerVelocity r e f) r := by
  apply DifferentiableAt.hasDerivAt
  have hD : 3*chordSq (1-r) r ≠ 0 := by dsimp [chordSq]; nlinarith [sq_nonneg (r-1/2)]
  have ho : DifferentiableAt ℝ (fun ρ => arcOffset (1-ρ) ρ) r := by
    unfold arcOffset
    have h : DifferentiableAt ℝ (fun ρ => (1-chordSq (1-ρ) ρ/4)/(3*chordSq (1-ρ) ρ)) r := by
      unfold chordSq at hD ⊢; fun_prop (disch := first | exact hD | norm_num)
    exact h.sqrt (arcOffset_bounds hr hr1).1.ne'
  unfold arcCenter point
  fun_prop

theorem derivative_constraint {a c : ℝ → Plane} {av cv : Plane} {r : ℝ} (ha : HasDerivAt a av r)
    (hc : HasDerivAt c cv r) (hh : ∀ᶠ s in 𝓝 r, dist (a s) (c s) = 1) :
    inner ℝ cv (a r-c r) = inner ℝ av (a r-c r) := by
  have heq : (fun _ : ℝ => (1:ℝ)) =ᶠ[𝓝 r] (fun x => ‖a x-c x‖^2) := hh.mono fun x hx => by change 1 = ‖a x-c x‖^2; rw [← dist_eq_norm,hx]; norm_num
  have h := ((ha.sub hc).norm_sq.congr_of_eventuallyEq heq).unique (hasDerivAt_const r 1)
  change 2 * inner ℝ (a r-c r) (av-cv) = 0 at h
  rw [inner_sub_right] at h
  linarith only [h,real_inner_comm cv (a r-c r),real_inner_comm av (a r-c r)]

set_option maxHeartbeats 1200000 in
theorem endpoint_speeds {r : ℝ} (hlo : 1-1/Real.sqrt 3 < r) (hhi : r < 1/2)
    {e f : Plane} (he : ‖e‖=1) (hf : ‖f‖=1) (hef : inner ℝ e f=1/2) :
    let R := 1-r
    let c := arcCenter R r e f
    let w := centerVelocity r e f
    0 ≤ inner ℝ w (R • e-c) + inner ℝ w (r • f-c) ∧ inner ℝ w (R • e-c) ≤ inner ℝ w (r • f-c) := by
  let R := 1-r
  let c := arcCenter R r e f
  let t := arcOffset R r
  let w := centerVelocity r e f
  have hr := minRadius_pos.trans hlo
  have hR : 0 < R := by dsimp [R]; linarith
  have hfe : inner ℝ f e=1/2 := (real_inner_comm ..).trans hef
  have near : ∀ᶠ ρ in 𝓝 r, dist ((1-ρ) • e) (arcCenter (1-ρ) ρ e f) = 1 ∧ dist (ρ • f) (arcCenter (1-ρ) ρ e f) = 1 := by
    filter_upwards [lt_mem_nhds hlo,gt_mem_nhds hhi] with ρ hρ hρ'
    have h := arc_center_geometry hρ.le hρ'.le he hf hef
    exact ⟨h.1,h.2.1⟩
  have hct := arcCenter_hasDerivAt hr (by linarith) e f
  have had : HasDerivAt (fun ρ : ℝ => (1-ρ) • e) (-e) r := by simpa using ((hasDerivAt_id r).const_sub 1).smul_const e
  have hbd : HasDerivAt (fun ρ : ℝ => ρ • f) f r := by simpa using (hasDerivAt_id r).smul_const f
  have hU : inner ℝ w (R • e-c) = inner ℝ (-e) (R • e-c) := derivative_constraint had hct (near.mono (fun _ => And.left))
  have hV : inner ℝ w (r • f-c) = inner ℝ f (r • f-c) := derivative_constraint hbd hct (near.mono (fun _ => And.right))
  change 0 ≤ inner ℝ w (R • e-c) + inner ℝ w (r • f-c) ∧ _
  rw [hU,hV]
  simp only [inner_neg_left,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he,hf,one_pow,mul_one]
  have hc' : c=point e f (R/2-t*(2*r-R)) (r/2-t*(2*R-r)) := rfl
  have hec : inner ℝ e c = R/2-t*(2*r-R) + (r/2-t*(2*R-r))/2 := by rw [hc']; simp [point,inner_add_right,real_inner_smul_right,he,hef]; ring
  have hfc : inner ℝ f c = (R/2-t*(2*r-R))/2 + (r/2-t*(2*R-r)) := by rw [hc']; simp [point,inner_add_right,real_inner_smul_right,hf,hfe]; ring
  constructor
  · rw [hec,hfc]
    nlinarith only [mul_nonneg (show 0 ≤ R-r by dsimp [R]; linarith) (show 0 ≤ t-1/2 from sub_nonneg.mpr (arcOffset_bounds hr (by linarith)).2)]
  · obtain ⟨_,_,k,m,hk,hm,hmv⟩ := arc_center_geometry hlo.le hhi.le he hf hef
    rw [show c=point e f (-k) (-m) from hmv]
    simp [point,inner_add_right,real_inner_smul_right,he,hef,hf,hfe]; linarith

theorem side_paired_speeds {r : ℝ} (hlo : 1-1/Real.sqrt 3 < r) (hhi : r < 1/2) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) (s : Side) (x : Plane) :
    let a := (1-r) • u s.val.1
    let b := (-r) • u s.val.2
    let c := sideCenter r u s
    let w := centerVelocity r (u s.val.1) (-u s.val.2)
    x ∈ halfArc (sideArc r u s) b a → 0 ≤ inner ℝ w (x-c) ∧
      0 ≤ inner ℝ w (x-c) + inner ℝ w (bisect a b x-c) := by
  let e := u s.val.1
  let f := -u s.val.2
  let a := (1-r) • e
  let b := (-r) • u s.val.2
  let c := sideCenter r u s
  have hef : inner ℝ e f=1/2 := by dsimp [e,f]; rw [inner_neg_right,frame_inner hu s.property]; ring
  have hfn : ‖f‖ = 1 := by simp [f,hu.1]
  have hb : b = r • f := by simp [b,f]
  have hd := arc_center_geometry hlo.le hhi.le (hu.1 _) hfn hef
  have ha1 : dist a c = 1 := hd.1
  have hb1 : dist b c = 1 := hb ▸ hd.2.1
  have hr := minRadius_pos.trans hlo
  have hR : 0 ≤ 1-r := by linarith
  have hna : ‖a‖=1-r := by simp [a,e,norm_smul_of_nonneg hR,hu.1]
  have hnb : ‖b‖=r := by simp [hb,norm_smul_of_nonneg hr.le,hfn]
  have hne : a ≠ b := fun hab => by rw [hab,hnb] at hna; linarith
  have ht := dist_triangle a 0 b
  rw [dist_zero_right,dist_zero_left,hna,hnb] at ht
  change x ∈ halfArc (sideArc r u s) b a → 0 ≤ inner ℝ (centerVelocity r e f) (x-c) ∧ _
  intro hx
  have hx' := hx.1
  rw [sideArc_eq_spindle hlo.le hhi.le hu s] at hx'
  have hUV := endpoint_speeds hlo hhi (hu.1 _) hfn hef
  apply paired_speed_from_endpoints ha1 hb1 (dist_pos.mpr hne) (by linarith) hx'.1 hx'.2 hx.2
  · rw [hb]; exact hUV.1
  · rw [hb]; exact hUV.2

end BlaschkeLebesgue.CircleSpeeds

end

section

open Set Metric Filter OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.Caps BlaschkeLebesgue.H2Endpoints BlaschkeLebesgue.CircularHexagons

open BlaschkeLebesgue.CircularSectors BlaschkeLebesgue.CircleReflection BlaschkeLebesgue.CircleSpeeds

open scoped Topology ContDiff

namespace BlaschkeLebesgue.CircleRadii

noncomputable def circleRadius (c n : Plane) : ℝ :=
  inner ℝ n c + Real.sqrt ((inner ℝ n c)^2 + 1 - ‖c‖^2)

private theorem discriminant {c : Plane} (hc : ‖c‖ < 1) (n : Plane) :
    |inner ℝ n c| < Real.sqrt ((inner ℝ n c)^2 + 1-‖c‖^2) := by
  apply Real.lt_sqrt_of_sq_lt
  rw [sq_abs]; nlinarith only [mul_pos (sub_pos.mpr hc) (show 0 < 1+‖c‖ by positivity)]

theorem circleRadius_pos {c : Plane} (hc : ‖c‖ < 1) (n : Plane) : 0 < circleRadius c n := by
  dsimp [circleRadius]; linarith [discriminant hc n,neg_le_abs (inner ℝ n c)]

private theorem radial_square {n : Plane} (hn : ‖n‖=1) (c : Plane) {t : ℝ} (ht : 0 ≤ t) :
    dist (t • n) c ^ 2 = t^2+‖c‖^2-2*t*inner ℝ n c := by
  rw [dist_eq_norm,norm_sub_square,norm_smul_of_nonneg ht,hn,real_inner_smul_left]; ring

theorem circleRadius_on_sphere {c n : Plane} (hc : ‖c‖ < 1) (hn : ‖n‖ = 1) :
    circleRadius c n • n ∈ sphere c 1 := by
  have hz := Real.sq_sqrt (show 0 ≤ (inner ℝ n c)^2+1-‖c‖^2 by nlinarith [sq_nonneg (inner ℝ n c),mul_pos (sub_pos.mpr hc) (show 0 < 1+‖c‖ by positivity)])
  apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
  rw [radial_square hn _ (circleRadius_pos hc n).le]; dsimp [circleRadius]; nlinarith only [hz]

theorem radial_disk_iff {c n : Plane} (hc : ‖c‖ < 1) (hn : ‖n‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    t • n ∈ closedBall c 1 ↔ t ≤ circleRadius c n := by
  let k := inner ℝ n c
  let d := Real.sqrt (k^2+1-‖c‖^2)
  have hst : |k| < d := discriminant hc n
  have hp : 0 < t-(k-d) := by linarith [le_abs_self k]
  have hd2 : d^2=k^2+1-‖c‖^2 := Real.sq_sqrt (by nlinarith [sq_nonneg k,mul_pos (sub_pos.mpr hc) (show 0 < 1+‖c‖ by positivity)])
  rw [mem_closedBall,← sq_le_sq₀ dist_nonneg zero_le_one,radial_square hn _ ht]
  change t^2+‖c‖^2-2*t*k ≤ 1^2 ↔ t ≤ k+d
  constructor
  · intro h
    by_contra! hh
    nlinarith only [h,hd2,mul_pos hp (sub_pos.mpr hh)]
  · intro h
    nlinarith only [hd2,mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr h)]

theorem wedge_scale {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (e f : Plane) : wedge (R • e) (r • f) = wedge e f := by
  ext x
  constructor
  · rintro ⟨s,t,hs,ht,h⟩; exact ⟨s*R,t*r,mul_nonneg hs hR.le,mul_nonneg ht hr.le,by simpa only [smul_smul] using h⟩
  · rintro ⟨s,t,hs,ht,h⟩; exact ⟨s/R,t/r,by positivity,by positivity,by simpa only [smul_smul,div_mul_cancel₀ _ hR.ne',div_mul_cancel₀ _ hr.ne'] using h⟩

def sideCone (u : Fin 3 → Plane) (s : Side) : Set Plane := wedge (u s.val.1) (-u s.val.2)

theorem wedge_eq_sideCone {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (u : Fin 3 → Plane) (s : Side) :
    sideWedge r u s = sideCone u s := by
  change wedge ((1-r) • _) ((-r) • _) = wedge _ _
  rw [neg_smul,← smul_neg,wedge_scale (sub_pos.mpr hr1) hr]

theorem hexagon_ray {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) (s : Side) {n : Plane} (hn : ‖n‖=1) (hcone : n ∈ sideCone u s) :
    let c := sideCenter r u s
    circleRadius c n • n ∈ sideArc r u s ∧ ∀ t : ℝ, 0 ≤ t → (t • n ∈ circularHexagon r u ↔ t ≤ circleRadius c n) := by
  let c := sideCenter r u s
  have h0 := (side_sector hlo hhi hu s).1
  have hc : ‖c‖ < 1 := by simpa [mem_ball,c] using h0
  have hW (t : ℝ) (ht : 0 ≤ t) : t • n ∈ sideWedge r u s := by
    rw [wedge_eq_sideCone (minRadius_pos.trans_le hlo) (by linarith)]
    obtain ⟨l,m,hl,hm,he⟩ := hcone
    exact ⟨t*l,t*m,mul_nonneg ht hl,mul_nonneg ht hm,by rw [he,smul_add,smul_smul,smul_smul]⟩
  refine ⟨⟨hW _ (circleRadius_pos hc n).le,circleRadius_on_sphere hc hn⟩,?_⟩
  intro t ht
  rw [← radial_disk_iff hc hn ht]
  constructor
  · intro hx; rw [hexagon_eq_disks hlo hhi hu] at hx; exact mem_iInter.mp hx s
  · intro hx
    exact ⟨s.val.1,s.val.2,s.property,(side_sector hlo hhi hu s).2.symm ▸ ⟨hW t ht,hx⟩⟩

theorem smooth_circleRadius {c n : Plane} (hc : ‖c‖<1) :
    ContDiffAt ℝ ∞ (fun p : Plane × Plane => circleRadius p.1 p.2) (c,n) := by
  have hn : (inner ℝ n c)^2 + 1 - ‖c‖^2 ≠ 0 := by nlinarith [sq_nonneg (inner ℝ n c),mul_pos (sub_pos.mpr hc) (show 0 < 1+‖c‖ by positivity)]
  have hi : ContDiffAt ℝ ∞ (fun p : Plane × Plane => inner ℝ p.2 p.1) (c,n) := contDiffAt_snd.inner ℝ contDiffAt_fst
  exact hi.add ((((hi.pow 2).add contDiffAt_const).sub (contDiffAt_fst.norm_sq ℝ)).sqrt hn)

theorem radial_velocity_normal {r : ℝ} (hlo : 1-1/Real.sqrt 3 < r) (hhi : r < 1/2) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) (s : Side) {n : Plane} (hn : ‖n‖=1) :
    let c := sideCenter r u s
    let v := centerVelocity r (u s.val.1) (-u s.val.2)
    let ρ := fun t => circleRadius (sideCenter t u s) n
    let x := ρ r • n
    HasDerivAt (fun t => ρ t • n) (deriv ρ r • n) r ∧ inner ℝ (deriv ρ r • n) (x-c) = inner ℝ v (x-c) := by
  let C := fun t => sideCenter t u s
  have hC : HasDerivAt C (centerVelocity r (u s.val.1) (-u s.val.2)) r :=
    arcCenter_hasDerivAt (minRadius_pos.trans hlo) (by linarith) _ _
  have hc : ‖C r‖ < 1 := by simpa [mem_ball,C] using (side_sector hlo.le hhi.le hu s).1
  let ρ := fun t => circleRadius (C t) n
  have hR : DifferentiableAt ℝ (fun z : Plane × Plane => circleRadius z.1 z.2) (C r,n) :=
    (smooth_circleRadius (n := n) hc).differentiableAt (by simp)
  have hρ : DifferentiableAt ℝ ρ r := by
    change DifferentiableAt ℝ ((fun z : Plane × Plane => circleRadius z.1 z.2) ∘ fun t : ℝ => (C t,n)) r
    apply DifferentiableAt.comp r _ (hC.differentiableAt.prodMk (differentiableAt_const n))
    exact hR
  have hd := hρ.hasDerivAt.smul_const n
  have hh : ∀ᶠ t in 𝓝 r, dist (ρ t • n) (C t) = 1 := by
    filter_upwards [lt_mem_nhds hlo,gt_mem_nhds hhi] with t ht h'
    apply circleRadius_on_sphere _ hn
    simpa [mem_ball,C] using (side_sector ht.le h'.le hu s).1
  exact ⟨hd,(derivative_constraint hd hC hh).symm⟩

end BlaschkeLebesgue.CircleRadii

end

section

open Set Metric Function

open scoped RealInnerProductSpace

open OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.Caps BlaschkeLebesgue.H2Endpoints BlaschkeLebesgue.CircularHexagons

open BlaschkeLebesgue.CircularSectors BlaschkeLebesgue.CircleReflection BlaschkeLebesgue.CircleRadii

namespace BlaschkeLebesgue.ComparisonCells

def chordCone (q a b : Plane) : Set Plane := {x | x-q ∈ wedge (a-q) (b-q)}

def innerCone (q a b : Plane) : Set Plane :=
  {x | ∃ s t : ℝ, 0 ≤ s ∧ s ≤ t ∧ x-q = s • (a-q) + t • (b-q)}

theorem half_subset_cone (q a b : Plane) : innerCone q a b ⊆ chordCone q a b :=
  fun _ ⟨s,t,hs,ht,h⟩ => ⟨s,t,hs,hs.trans ht,h⟩

private theorem tangent_strict {b c x : Plane} (hb : dist b c=1) (hx : x∈ball c 1) :
    ⟪b-c,x-b⟫ < 0 := by
  have hn : ‖b-c‖=1 := by rwa [←dist_eq_norm]
  have hn' : ‖x-c‖<1 := by simpa [mem_ball,dist_eq_norm] using hx
  have h := real_inner_le_norm (b-c) (x-c)
  rw [show x-b=(x-c)-(b-c) by abel,inner_sub_right,real_inner_self_eq_norm_sq,hn]
  rw [hn,one_mul] at h
  linarith

theorem chordCone_wedge {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r≤1/2)
    {u : Fin 3→Plane} (hu : IsEquilateralFrame u) (i : Side) :
    let a := (1-r) • u i.val.1
    let b := (-r) • u i.val.2
    let q := axisPoint r (u i.val.1)
    chordCone q a b ∩ ball (sideCenter r u i) 1 ⊆ sideWedge r u i := by
  let e := u i.val.1
  let f := -u i.val.2
  let R := 1-r
  let ξ := (1-2*r)/(2-3*r)
  let q := ξ • e
  let a := R • e
  let b := r • f
  let c := arcCenter R r e f
  have hbform : (-r) • u i.val.2 = b := by simp [b,f]
  change chordCone q a ((-r) • u i.val.2) ∩ ball c 1 ⊆ _
  rw [hbform]
  have hr := minRadius_pos.trans_le hlo
  have hR : 0<R := by dsimp [R]; linarith
  have hden : 0<2-3*r := by linarith
  have hξ : 0≤ξ := div_nonneg (by linarith) hden.le
  have hξR : ξ≤R := by dsimp [ξ]; rw [div_le_iff₀ hden]; dsimp [R]; nlinarith [sq_nonneg (r-1/2)]
  have hef : ⟪e,f⟫ = 1/2 := by dsimp [e,f]; rw [inner_neg_right,frame_inner hu i.property]; ring
  have he : ‖e‖=1 := hu.1 _
  have hf : ‖f‖=1 := by simp [f,hu.1]
  obtain ⟨ha,hb,k,m,hk,hm,hc⟩ := arc_center_geometry hlo hhi he hf hef
  change dist a c = 1 at ha
  change dist b c = 1 at hb
  have hqseg : q ∈ segment ℝ 0 a := (axisPoint_geometry hlo hhi he hf hef).1
  have hq : q∈closedBall c 1 := (convex_closedBall c 1).segment_subset
    (ball_subset_closedBall (side_sector hlo hhi hu i).1) (mem_closedBall.mpr ha.le) hqseg
  have hA : 0≤⟪b-c,a-q⟫ := by
    have hA' : a-q=(R-ξ) • e := (sub_smul R ξ e).symm
    have hfe : ⟪f,e⟫=1/2 := (real_inner_comm e f).trans hef
    rw [hA',real_inner_smul_right]
    apply mul_nonneg (sub_nonneg.mpr hξR)
    change 0 ≤ ⟪r • f-arcCenter R r e f,e⟫
    rw [hc]
    simp only [point,inner_sub_left,inner_add_left,real_inner_smul_left,hfe,real_inner_self_eq_norm_sq,he]
    linarith
  have hB : 0≤⟪b-c,b-q⟫ := by
    have hb' : ‖b-c‖=1 := by rwa [←dist_eq_norm]
    have hq' : ‖q-c‖≤1 := by simpa [mem_closedBall,dist_eq_norm] using hq
    have h := real_inner_le_norm (b-c) (q-c)
    rw [hb',one_mul] at h
    rw [show b-q=(b-c)-(q-c) by abel,inner_sub_right,real_inner_self_eq_norm_sq,hb']
    linarith
  rintro x ⟨⟨s,t,hs,ht,hx⟩,hd⟩
  have ht1 : t<1 := by
    by_contra! h
    have hx' : x-b=s • (a-q)+(t-1) • (b-q) := by
      rw [sub_smul,one_smul,←add_sub_assoc,←hx]; abel
    have hn := tangent_strict hb hd
    rw [hx',inner_add_right,real_inner_smul_right,real_inner_smul_right] at hn
    linarith only [hn,mul_nonneg hs hA,mul_nonneg (sub_nonneg.mpr h) hB]
  rw [wedge_eq_sideCone hr (by linarith)]
  refine ⟨(1-t)*ξ+s*(R-ξ),t*r,add_nonneg (mul_nonneg (sub_nonneg.mpr ht1.le) hξ)
      (mul_nonneg hs (sub_nonneg.mpr hξR)),mul_nonneg ht hr.le,?_⟩
  have hGet := sub_eq_iff_eq_add.mp hx
  rw [hGet]
  change s • (R • e-ξ • e)+t • (r • f-ξ • e)+ξ • e = _ • e + _ • f
  module

theorem chordCone_inside {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r≤1/2)
    {u : Fin 3→Plane} (hu : IsEquilateralFrame u) (i : Side) :
    let a := (1-r) • u i.val.1
    let b := (-r) • u i.val.2
    let q := axisPoint r (u i.val.1)
    chordCone q a b ∩ ball (sideCenter r u i) 1 ⊆ interior (circularHexagon r u) :=
  fun _ hx => side_open_disk_mem_interior hlo hhi hu (chordCone_wedge hlo hhi hu i hx) hx.2

end BlaschkeLebesgue.ComparisonCells

end

section

open Set Metric Function

open scoped RealInnerProductSpace

open OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.Caps BlaschkeLebesgue.H2Endpoints BlaschkeLebesgue.CircularHexagons

open BlaschkeLebesgue.CircularSectors BlaschkeLebesgue.CircleReflection

namespace BlaschkeLebesgue.ComparisonCells

noncomputable def axes (q a b : Plane) (h : LinearIndependent ℝ ![a-q,b-q]) :
    Module.Basis (Fin 2) ℝ Plane :=
  Module.Basis.mk h ((h.span_eq_top_of_card_eq_finrank (by simp [finrank_euclideanSpace])).ge)

noncomputable def coeff {q a b : Plane} (h : LinearIndependent ℝ ![a-q,b-q])
    (i : Fin 2) : Plane →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ((axes q a b h).coord i)

theorem coord_expansion {q a b : Plane} (h : LinearIndependent ℝ ![a-q,b-q]) (x : Plane) :
    x-q=coeff h 0 (x-q) • (a-q)+coeff h 1 (x-q) • (b-q) := by
  have hs := (axes q a b h).sum_repr (x-q)
  simpa [Fin.sum_univ_two,axes,coeff,Module.Basis.coord_apply] using hs.symm

theorem coord_vector {q a b : Plane} (h : LinearIndependent ℝ ![a-q,b-q]) :
    coeff h 0 (a-q)=1 ∧ coeff h 0 (b-q)=0 ∧ coeff h 1 (a-q)=0 ∧ coeff h 1 (b-q)=1 := by
  have hc (i j : Fin 2) : coeff h i (![a-q,b-q] j)=if j=i then 1 else 0 :=
    Module.Basis.mk_coord_apply (i := i) (j := j)
  exact ⟨by simpa using hc 0 0,by simpa using hc 0 1,by simpa using hc 1 0,by simpa using hc 1 1⟩

theorem mem_inner_iff {q a b : Plane} (h : LinearIndependent ℝ ![a-q,b-q]) {x : Plane} :
    x∈innerCone q a b ↔ 0 ≤ coeff h 0 (x-q) ∧ coeff h 0 (x-q) ≤ coeff h 1 (x-q) := by
  obtain ⟨h0,h1,h2,h3⟩ := coord_vector h
  constructor
  · rintro ⟨s,t,hs,ht,hx⟩
    simpa only [hx,map_add,map_smul,h0,h1,h2,h3,smul_eq_mul,mul_zero,zero_add,mul_one,add_zero] using And.intro hs ht
  · rintro ⟨hs,ht⟩
    exact ⟨_,_,hs,ht,coord_expansion h x⟩

theorem coeff_reflection {q a b : Plane} (h : LinearIndependent ℝ ![a-q,b-q]) (hq : bisect a b q=q) (x : Plane) :
    coeff h 0 (bisect a b x-q)=coeff h 1 (x-q) ∧ coeff h 1 (bisect a b x-q)=coeff h 0 (x-q) := by
  let E := bisect a b
  have hq' : E q=q := hq
  have hd (y : Plane) : E.linearIsometryEquiv (y-q)=E y-q := by simpa only [vsub_eq_sub,hq'] using E.map_vsub y q
  have he : bisect a b x-q=coeff h 0 (x-q) • (b-q)+coeff h 1 (x-q) • (a-q) := by
    calc E x-q = E.linearIsometryEquiv (x-q) := (hd x).symm
         _ = _ := by conv_lhs => rw [coord_expansion h x,map_add,map_smul,map_smul,hd,hd]; simp only [E,bisect_left,bisect_right]
  obtain ⟨h0,h1,h2,h3⟩ := coord_vector h
  simp only [he,map_add,map_smul,h0,h1,h2,h3,smul_eq_mul,mul_zero,zero_add,mul_one,add_zero,and_self]

theorem coeff_equal_fixed {q a b : Plane} (h : LinearIndependent ℝ ![a-q,b-q]) (hq : bisect a b q=q)
    {x : Plane} (hx : coeff h 0 (x-q)=coeff h 1 (x-q)) : bisect a b x=x := by
  have hcoeff := coeff_reflection h hq x
  apply sub_left_injective (b := q)
  change bisect a b x-q=x-q
  rw [coord_expansion h (bisect a b x),hcoeff.1,hcoeff.2,hx]
  simpa only [hx] using (coord_expansion h x).symm

theorem independent_axes {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r≤1/2)
    {u : Fin 3→Plane} (hu : IsEquilateralFrame u) (i : Side) :
    let a := (1-r) • u i.val.1
    let b := (-r) • u i.val.2
    let q := axisPoint r (u i.val.1)
    LinearIndependent ℝ ![a-q,b-q] := by
  let e := u i.val.1
  let f := -u i.val.2
  let ξ := (1-2*r)/(2-3*r)
  let q := ξ • e
  let A := (1-r) • e-q
  let B := r • f-q
  have hbform : (-r) • u i.val.2 = r • f := by simp [f]
  change LinearIndependent ℝ ![A,(-r) • u i.val.2 - q]
  rw [hbform,linearIndependent_fin2]
  change B≠0 ∧ ∀ k : ℝ, k • B ≠ A
  have hr := minRadius_pos.trans_le hlo
  have hden : 0<2-3*r := by linarith
  have hξ : ξ<1-r := by
    dsimp [ξ]; rw [div_lt_iff₀ hden]; nlinarith [sq_nonneg (r-1/2)]
  have hef : ⟪e,f⟫ = 1/2 := by dsimp [e,f]; rw [inner_neg_right,frame_inner hu i.property]; ring
  have hfe : ⟪f,e⟫ = 1/2 := (real_inner_comm e f).trans hef
  have he : ‖e‖=1 := hu.1 _
  have hf : ‖f‖=1 := by simp [f,hu.1]
  let d := fun x : Plane => 2*⟪f,x⟫-⟪e,x⟫
  have hA : d A=0 := by simp only [d,A,q,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he,hfe]; ring
  have hB : d B=3*r/2 := by simp only [d,B,q,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he,hf,hfe,hef]; ring
  have ha : A≠0 := by
    have h : A=(1-r-ξ) • e := (sub_smul _ _ _).symm
    rw [h]; exact smul_ne_zero (sub_ne_zero.mpr hξ.ne') (by intro he0; simp [he0] at he)
  refine ⟨fun hh => ?_,fun k hh => ?_⟩
  · rw [hh] at hB
    dsimp [d] at hB
    simp only [inner_zero_right,mul_zero,sub_zero] at hB
    linarith
  · have h : k*(3*r/2)=0 := by
      calc _ = k*d B := by rw [hB]
           _ = d (k • B) := by dsimp [d]; simp only [real_inner_smul_right]; ring
           _ = 0 := hh ▸ hA
    have hk := (mul_eq_zero.mp h).resolve_right (by positivity)
    simp only [hk,zero_smul] at hh
    exact ha hh.symm

end BlaschkeLebesgue.ComparisonCells

end

section

open Set Metric Filter Function MeasureTheory Topology

open scoped RealInnerProductSpace ENNReal ContDiff

open OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

namespace BlaschkeLebesgue.ShapeVariation

noncomputable def Deformation.identity : Deformation where
  map := Homeomorph.refl Plane
  inverseLip := ⟨1, LipschitzWith.id⟩
  regular := univ
  isOpen_regular := isOpen_univ
  regular_ae := by simp
  image_regular_ae := by simp
  smoothOn := contDiff_id.contDiffOn
  inverseSmoothOn := contDiff_id.contDiffOn

theorem sobolev_variational_inequality {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1 ≤ p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G) :
    firstEigenvalue K p*(∫ x, |u x|^p) ≤ ∫ x, ‖G x‖^p := by
  have hm : 0 ≤ ∫ x, |u x|^p := integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  obtain h0 | hpos := hm.eq_or_lt
  · rw [← h0,mul_zero]; exact integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  · have hJ (x) : Deformation.identity.jac x = 1 := by
      simp [Deformation.identity,Deformation.jac,ContinuousLinearMap.det]
    have h := Deformation.identity.eigenvalue_le_sobolev_transport hK hp (M := 1) (L := 1)
      zero_le_one zero_le_one (by simp [hJ]) (by simp [Deformation.identity]) hz
      (by simpa only [hJ,one_mul] using hpos)
    apply (le_div_iff₀ hpos).mp
    simp only [hJ,one_mul] at h
    simpa [Deformation.identity] using h

private theorem lp_approx_add_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {q : ℝ≥0∞} (hq : 1 ≤ q) (u v : ℕ → Plane → V) (a b : Plane → V) (t : ℝ)
    (hu : ∀ n, MemLp (u n) q volume) (ha : MemLp a q volume)
    (h1 : Tendsto (fun n => lpNorm (u n-a) q volume) atTop (𝓝 0))
    (h2 : Tendsto (fun n => lpNorm (v n-b) q volume) atTop (𝓝 0)) :
    Tendsto (fun n => lpNorm ((u n+t • v n)-(a+t • b)) q volume) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => lpNorm_nonneg)
    (g := fun n => lpNorm (u n-a) q volume+‖t‖*lpNorm (v n-b) q volume)
  · intro n
    rw [show (u n+t • v n)-(a+t • b) = (u n-a)+t • (v n-b) by rw [smul_sub]; abel]
    simpa only [lpNorm_const_smul, coe_nnnorm] using
      lpNorm_add_le ((hu n).sub ha) (g := t • (v n-b)) hq
  · simpa using h1.add (h2.const_mul ‖t‖)

theorem ZeroTraceTrial.add_smul {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1 ≤ p)
    {u v : Plane → ℝ} {G H : Plane → Plane →L[ℝ] ℝ} (hu : ZeroTraceTrial K p u G)
    (hv : ZeroTraceTrial K p v H) (t : ℝ) : ZeroTraceTrial K p (u+t • v) (G+t • H) := by
  obtain ⟨hu,hG,f,hf,hfu,hfG⟩ := hu
  obtain ⟨hv,hH,g,hg,hgv,hgH⟩ := hv
  have hc (n) : HasCompactSupport (f n) :=
    hK.of_isClosed_subset (isClosed_tsupport _) ((hf n).2.trans interior_subset)
  have hq : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hgrad (n) : fderiv ℝ (f n+t • g n) = fderiv ℝ (f n)+t • fderiv ℝ (g n) := by
    funext x
    have hf' := ((hf n).1.differentiable (by simp)).differentiableAt (x := x)
    have hg' := ((hg n).1.differentiable (by simp)).differentiableAt (x := x)
    exact ((hf'.hasFDerivAt).add (hg'.hasFDerivAt.const_smul t)).fderiv
  unfold ZeroTraceTrial
  refine And.intro ?_ (And.intro ?_ ?_)
  · exact hu.add (hv.const_smul t)
  · exact MemLp.add (f := G) (g := t • H) hG (MemLp.const_smul (f := H) hH t)
  refine Exists.intro (fun (n : ℕ) => f n+t • g n) ?_
  refine And.intro ?_ (And.intro ?_ ?_)
  · intro n
    refine ⟨(hf n).1.add ((hg n).1.const_smul t),?_⟩
    apply (tsupport_add (f n) (t • g n)).trans
    exact union_subset (hf n).2 ((tsupport_smul_subset_right (fun _ : Plane => t) (g n)).trans (hg n).2)
  · exact lp_approx_add_smul hq f g u v t (fun n => (hf n).1.continuous.memLp_of_hasCompactSupport
      (hc n)) hu hfu hgv
  · simp only [hgrad]
    exact lp_approx_add_smul hq (fun n => fderiv ℝ (f n)) (fun n => fderiv ℝ (g n)) G H t (fun n => ((hf n).1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
      ((hc n).fderiv ℝ)) hG hfG hgH

theorem lp_energy_variation {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {p : ℝ} (hp : 1 < p)
    (f g : Plane → V) (hf : MemLp f (ENNReal.ofReal p) volume)
    (hg : MemLp g (ENNReal.ofReal p) volume) (hfm : Measurable f) (hgm : Measurable g) :
    HasDerivAt (fun t : ℝ => ∫ x, ‖f x+t • g x‖^p)
      (p * ∫ x, ‖f x‖^(p-2)*⟪f x,g x⟫) 0 := by
  let W (x : Plane) := ‖f x‖+‖g x‖
  have h0 := zero_lt_one.trans hp
  have hInt : Integrable (fun x => W x^p) := by
    have hi := (hf.norm.add hg.norm).integrable_norm_rpow (by simp [h0]) (by simp)
    simpa only [W, ENNReal.toReal_ofReal h0.le, Pi.add_apply, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] using hi
  have h := material_energy_derivative hp zero_le_one (fun _ _ => (1:ℝ)) (fun _ _ => 0)
    (fun t x => f x+t • g x) (fun _ x => g x) W (Eventually.of_forall fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
    hInt (fun _ => measurable_const) (fun t => hfm.add (hgm.const_smul t)) measurable_const hgm ?_
  · rw [← integral_const_mul]
    simpa only [zero_mul,one_mul,zero_smul,add_zero,zero_add,mul_assoc] using h
  · filter_upwards with x
    intro t ht
    have ht' : |t| ≤ 1 := by
      exact le_of_lt (by simpa only [mem_ball,Real.dist_eq,sub_zero] using ht)
    refine ⟨hasDerivAt_const _ _,?_,by norm_num,by norm_num,?_,?_⟩
    · simpa using ((hasDerivAt_id t).smul_const (g x)).const_add (f x)
    · rw [one_mul]
      apply (norm_add_le _ _).trans
      apply add_le_add le_rfl
      simpa [norm_smul, Real.norm_eq_abs] using mul_le_mul_of_nonneg_right ht' (norm_nonneg (g x))
    · dsimp [W]; linarith [norm_nonneg (f x)]

theorem ground_state_weak_equation {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1 < p)
    {u v : Plane → ℝ} {G H : Plane → Plane →L[ℝ] ℝ} (hu : ZeroTraceTrial K p u G)
    (hv : ZeroTraceTrial K p v H) (hum : Measurable u) (hvm : Measurable v)
    (hGm : Measurable G) (hHm : Measurable H)
    (hground : (∫ x, ‖G x‖^p)=firstEigenvalue K p*(∫ x, |u x|^p)) :
    (∫ x, ‖G x‖^(p-2)*⟪(InnerProductSpace.toDual ℝ Plane).symm (G x),
      (InnerProductSpace.toDual ℝ Plane).symm (H x)⟫) =
      firstEigenvalue K p*(∫ x, |u x|^(p-2)*(u x*v x)) := by
  let ref := (InnerProductSpace.toDual ℝ Plane).symm
  let g (x : Plane) := ref (G x)
  let h (x : Plane) := ref (H x)
  have hgn (x) : ‖g x‖=‖G x‖ := ref.norm_map _
  have hhn (x) : ‖h x‖=‖H x‖ := ref.norm_map _
  have hgm : Measurable g := ref.continuous.measurable.comp hGm
  have hhm : Measurable h := ref.continuous.measurable.comp hHm
  have hg : MemLp g (ENNReal.ofReal p) volume :=
    hu.2.1.norm.mono' hgm.aestronglyMeasurable (Eventually.of_forall fun x => (hgn x).le)
  have hh : MemLp h (ENNReal.ofReal p) volume :=
    hv.2.1.norm.mono' hhm.aestronglyMeasurable (Eventually.of_forall fun x => (hhn x).le)
  let F (t : ℝ) := (∫ x, ‖g x+t • h x‖^p)-firstEigenvalue K p*(∫ x, ‖u x+t • v x‖^p)
  have hd := (lp_energy_variation hp g h hg hh hgm hhm).fun_sub
    ((lp_energy_variation hp u v hu.1 hv.1 hum hvm).const_mul (firstEigenvalue K p))
  have hB (x) (t : ℝ) : ‖g x+t • h x‖=‖(G+t • H) x‖ := by
    change ‖ref (G x)+t • ref (H x)‖=‖G x+t • H x‖
    rw [← ref.map_smul,← map_add,ref.norm_map]
  have hz : F 0=0 := by simp [F,hgn,Real.norm_eq_abs,hground]
  have hmin : IsLocalMin F 0 := by
    apply Eventually.of_forall
    intro t
    change F 0 ≤ F t
    rw [hz]
    apply sub_nonneg.mpr
    simpa only [hB,Pi.add_apply,Pi.smul_apply,Real.norm_eq_abs] using
      sobolev_variational_inequality hK hp.le (hu.add_smul hK hp.le hv t)
  have he := hmin.hasDerivAt_eq_zero hd
  simp only [hgn,Real.norm_eq_abs, RCLike.inner_apply, conj_trivial, mul_comm (v _) (u _)] at he
  change (∫ x, ‖G x‖^(p-2)*⟪g x,h x⟫) = _
  apply (mul_left_cancel₀ (ne_of_gt (zero_lt_one.trans hp)) : p*_ = p*_ → _)
  convert sub_eq_zero.mp he using 1
  ring

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Filter MeasureTheory Topology

open scoped RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation

namespace BlaschkeLebesgue.MixedBoundaryTests

noncomputable def flux (p : ℝ) (G H : Plane →L[ℝ] ℝ) : ℝ :=
  ‖G‖^(p-2)*⟪(InnerProductSpace.toDual ℝ Plane).symm G,(InnerProductSpace.toDual ℝ Plane).symm H⟫

noncomputable def mass (p u v : ℝ) : ℝ := |u|^(p-2)*(u*v)

theorem flux_add_smul (p a b : ℝ) (G H N : Plane →L[ℝ] ℝ) :
    flux p G (a • H+b • N) = a*flux p G H+b*flux p G N := by
  simp [flux,inner_add_right]
  ring

private theorem cutoff_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {χ φ : X → ℝ} (hm : Measurable χ) (hb : ∀ᵐ x ∂μ, 0 ≤ χ x ∧ χ x ≤ 1)
    (hφ : Integrable φ μ) : Integrable (fun x => χ x*φ x) μ := by
  apply hφ.mono (hm.aestronglyMeasurable.mul hφ.aestronglyMeasurable)
  filter_upwards [hb] with x hx
  rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg hx.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hx.2

private theorem cutoff_tendsto {X : Type*} [MeasurableSpace X] {μ : Measure X} (χ : ℕ → X → ℝ)
    (hm : ∀ n, Measurable (χ n)) (hb : ∀ n, ∀ᵐ x ∂μ, 0 ≤ χ n x ∧ χ n x ≤ 1)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => χ n x) atTop (𝓝 1)) (φ : X → ℝ) (hφ : Integrable φ μ) :
    Tendsto (fun n => ∫ x, χ n x*φ x ∂μ) atTop (𝓝 (∫ x, φ x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖φ x‖)
    (fun n => (hm n).aestronglyMeasurable.mul hφ.aestronglyMeasurable) hφ.norm
  · intro n
    filter_upwards [hb n] with x hx
    rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg hx.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hx.2
  · filter_upwards [hlim] with x hx
    simpa using hx.mul_const (φ x)

theorem supersolution_of_signed_layer {K F : Set Plane} (hK : IsCompact K) (hF : MeasurableSet F)
    {p : ℝ} (hp : 1 < p) {u v : Plane → ℝ} {G H : Plane → Plane →L[ℝ] ℝ}
    (hu : ZeroTraceTrial K p u G) (hum : Measurable u) (hGm : Measurable G)
    (hground : (∫ x, ‖G x‖^p)=firstEigenvalue K p*(∫ x, |u x|^p))
    (hvm : Measurable v) (hHm : Measurable H)
    (χ : ℕ → Plane → ℝ) (N : ℕ → Plane → Plane →L[ℝ] ℝ)
    (hχm : ∀ n, Measurable (χ n)) (hNm : ∀ n, Measurable (N n))
    (hχ : ∀ n, ∀ᵐ x ∂volume.restrict F, 0 ≤ χ n x ∧ χ n x ≤ 1)
    (hlim : ∀ᵐ x ∂volume.restrict F, Tendsto (fun n => χ n x) atTop (𝓝 1))
    (htest : ∀ n, ZeroTraceTrial K p (F.indicator (fun x => χ n x*v x))
      (F.indicator (fun x => χ n x • H x+v x • N n x)))
    (hInt : IntegrableOn (fun x => flux p (G x) (H x)) F)
    (hmInt : IntegrableOn (fun x => mass p (u x) (v x)) F)
    (hErr : ∀ n, IntegrableOn (fun x => v x*flux p (G x) (N n x)) F)
    (hSign : ∀ n, ∀ᵐ x ∂volume.restrict F, 0 ≤ v x ∧ flux p (G x) (N n x) ≤ 0) :
    firstEigenvalue K p*(∫ x in F, mass p (u x) (v x)) ≤ ∫ x in F, flux p (G x) (H x) := by
  have hvol := cutoff_tendsto χ hχm hχ hlim _ hInt
  have hmass := (cutoff_tendsto χ hχm hχ hlim _ hmInt).const_mul (firstEigenvalue K p)
  apply le_of_tendsto_of_tendsto hmass hvol (Eventually.of_forall fun n => ?_)
  have h := ground_state_weak_equation hK hp hu (htest n) hum (((hχm n).mul hvm).indicator hF) hGm
    ((((hχm n).smul hHm).add (hvm.smul (hNm n))).indicator hF) hground
  change (∫ x, flux p (G x) (F.indicator (fun x => χ n x • H x+v x • N n x) x)) =
    firstEigenvalue K p*∫ x, mass p (u x) (F.indicator (fun x => χ n x*v x) x) at h
  have hflux (x : Plane) : flux p (G x) (F.indicator (fun y => χ n y • H y+v y • N n y) x) =
      F.indicator (fun y => χ n y*flux p (G y) (H y)+v y*flux p (G y) (N n y)) x := by
    by_cases hx : x ∈ F
    · simp only [indicator_of_mem hx,flux_add_smul]
    · simp [indicator_of_notMem hx,flux]
  have hm (x : Plane) : mass p (u x) (F.indicator (fun y => χ n y*v y) x) =
      F.indicator (fun y => χ n y*mass p (u y) (v y)) x := by
    by_cases hx : x ∈ F
    · simp only [indicator_of_mem hx,mass]; ring
    · simp [indicator_of_notMem hx,mass]
  simp only [hflux, hm, integral_indicator hF,integral_add (cutoff_integrable (hχm n) (hχ n) hInt) (hErr n)] at h
  have he : (∫ x in F, v x*flux p (G x) (N n x)) ≤ 0 :=
    integral_nonpos_of_ae ((hSign n).mono fun x hx => mul_nonpos_of_nonneg_of_nonpos hx.1 hx.2)
  linarith

theorem rigid_flux (p : ℝ) (G H : Plane →L[ℝ] ℝ) (L : Plane ≃ₗᵢ[ℝ] Plane) :
    flux p (G.comp L.toContinuousLinearEquiv.toContinuousLinearMap)
      (H.comp L.toContinuousLinearEquiv.toContinuousLinearMap) = flux p G H := by
  let S := (InnerProductSpace.toDual ℝ Plane).symm
  let A := L.toContinuousLinearEquiv.toContinuousLinearMap
  have hn (v : Plane →L[ℝ] ℝ) : ‖v.comp A‖=‖v‖ :=
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv v L
  have hsum : ‖S (G.comp A)+S (H.comp A)‖ = ‖S G+S H‖ := by
    rw [←map_add, ←map_add, S.norm_map, S.norm_map]
    exact hn (G+H)
  have h1 := norm_add_sq_real (S (G.comp A)) (S (H.comp A))
  have h2 := norm_add_sq_real (S G) (S H)
  rw [hsum,S.norm_map,S.norm_map,hn,hn] at h1
  rw [S.norm_map,S.norm_map] at h2
  change ‖G.comp A‖^(p-2)*⟪S (G.comp A),S (H.comp A)⟫ = ‖G‖^(p-2)*⟪S G,S H⟫
  rw [hn]
  congr 1
  linarith

theorem doubled_integral (e : Plane ≃ᵃⁱ[ℝ] Plane) {F : Set Plane} (hF : MeasurableSet F)
    (hd : Disjoint F (e '' F)) (Q : Plane → ℝ) (hQ : Integrable Q)
    (hout : ∀ᵐ x, x ∉ F ∪ e '' F → Q x=0)
    (heven : ∀ᵐ x ∂volume.restrict F, Q (e x)=Q x) :
    (∫ x, Q x) = 2*(∫ x in F, Q x) := by
  have hF' : MeasurableSet (e '' F) := e.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hF
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hout, setIntegral_union hd hF' hQ.integrableOn hQ.integrableOn,
    (BlaschkeLebesgue.Caps.rigid_measurePreserving e).setIntegral_image_emb e.toHomeomorph.measurableEmbedding,
    integral_congr_ae heven, two_mul]

theorem weak_identity_of_even_extension {K F : Set Plane} (hK : IsCompact K)
    (e : Plane ≃ᵃⁱ[ℝ] Plane) (hF : MeasurableSet F) (hd : Disjoint F (e '' F)) {p : ℝ} (hp : 1 < p)
    {u v : Plane → ℝ} {G H : Plane → Plane →L[ℝ] ℝ} (hu : ZeroTraceTrial K p u G)
    (hv : ZeroTraceTrial K p v H) (hum : Measurable u) (hvm : Measurable v)
    (hGm : Measurable G) (hHm : Measurable H)
    (hground : (∫ x, ‖G x‖^p)=firstEigenvalue K p*(∫ x, |u x|^p))
    (hi : Integrable (fun x => flux p (G x) (H x))) (hmi : Integrable (fun x => mass p (u x) (v x)))
    (hout : ∀ᵐ x, x ∉ F ∪ e '' F → v x=0 ∧ H x=0)
    (hpair : ∀ᵐ x ∂volume.restrict F,
      u (e x)=u x ∧ v (e x)=v x ∧
      (G (e x)).comp e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap = G x ∧
      (H (e x)).comp e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap = H x) :
    (∫ x in F, flux p (G x) (H x))=firstEigenvalue K p*(∫ x in F, mass p (u x) (v x)) := by
  have h := ground_state_weak_equation hK hp hu hv hum hvm hGm hHm hground
  change (∫ x, flux p (G x) (H x))=firstEigenvalue K p*∫ x, mass p (u x) (v x) at h
  have h1 := doubled_integral e hF hd _ hi
    (hout.mono fun x hx ho => by simp [(hx ho).2,flux]) (hpair.mono fun x hx => ?_)
  · have h2 := doubled_integral e hF hd _ hmi
      (hout.mono fun x hx ho => by simp [(hx ho).1,mass]) (hpair.mono fun x hx => ?_)
    · rw [h1,h2] at h
      linarith
    · simp only [hx.1,hx.2.1]
  · rw [←hx.2.2.1,←hx.2.2.2,rigid_flux]

end BlaschkeLebesgue.MixedBoundaryTests

end

section

open Set Filter Function Metric MeasureTheory Topology

open scoped RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.Caps

namespace BlaschkeLebesgue.Polarization

noncomputable def sort (e : Plane ≃ᵃⁱ[ℝ] Plane) (F : Set Plane) (f : Plane → ℝ) (x : Plane) : ℝ := by
  classical
  exact if x ∈ F then max (f x) (f (e x)) else min (f x) (f (e x))

theorem split_reflection (e : Plane ≃ᵃⁱ[ℝ] Plane) {F : Set Plane} (hF : MeasurableSet F)
    (hd : Disjoint F (e '' F)) (hcover : ∀ᵐ x, x ∈ F ∪ e '' F)
    (g : Plane → ℝ) (hg : Integrable g) :
    (∫ x, g x) = ∫ x in F, g x+g (e x) := by
  have hm := rigid_measurePreserving e
  have hI : Integrable (fun x => g (e x)) :=
    (hm.integrable_comp_emb e.toHomeomorph.measurableEmbedding).mpr hg
  have hF' : MeasurableSet (e '' F) := e.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hF
  rw [←setIntegral_eq_integral_of_ae_compl_eq_zero (hcover.mono fun x hx h => False.elim (h hx)),
    setIntegral_union hd hF' hg.integrableOn hg.integrableOn,
    hm.setIntegral_image_emb e.toHomeomorph.measurableEmbedding, integral_add hg.integrableOn hI.integrableOn]

private theorem paired {a b U V : ℝ} :
    U*max a b+V*min a b-(U*a+V*b) = (U-V)*max (b-a) 0 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h,min_eq_left h,max_eq_left (sub_nonneg.mpr h)]; ring
  · rw [max_eq_left h,min_eq_right h,max_eq_right (sub_nonpos.mpr h)]; ring

theorem weighted_moment_gain (e : Plane ≃ᵃⁱ[ℝ] Plane) (hinvol : Involutive e)
    {F : Set Plane} (hF : MeasurableSet F) (hd : Disjoint F (e '' F))
    (hcover : ∀ᵐ x, x ∈ F ∪ e '' F) (W f : Plane → ℝ)
    (hI : Integrable (fun x => W x*f x)) (hJ : Integrable (fun x => W x*sort e F f x)) :
    (∫ x, W x*sort e F f x)-(∫ x, W x*f x) =
      ∫ x in F, (W x-W (e x))*max (f (e x)-f x) 0 := by
  have hI' := ((rigid_measurePreserving e).integrable_comp_emb e.toHomeomorph.measurableEmbedding).mpr hI
  have hJ' := ((rigid_measurePreserving e).integrable_comp_emb e.toHomeomorph.measurableEmbedding).mpr hJ
  have hi : IntegrableOn (fun x => W x*f x+W (e x)*f (e x)) F := (hI.add hI').integrableOn
  have hj : IntegrableOn (fun x => W x*sort e F f x+W (e x)*sort e F f (e x)) F := (hJ.add hJ').integrableOn
  rw [split_reflection e hF hd hcover _ hJ,split_reflection e hF hd hcover _ hI,
    ← integral_sub hj hi]
  apply setIntegral_congr_fun hF
  intro x hx
  have hex : e x ∉ F := fun hf => disjoint_left.mp hd hf (mem_image_of_mem _ hx)
  simp only [sort,if_pos hx,if_neg hex,hinvol x]
  rw [min_comm (f (e x)) (f x)]
  exact paired

theorem near_side_dominates (e : Plane ≃ᵃⁱ[ℝ] Plane) (hinvol : Involutive e)
    {F : Set Plane} (hF : MeasurableSet F) (hd : Disjoint F (e '' F))
    (hcover : ∀ᵐ x, x ∈ F ∪ e '' F) (W f : Plane → ℝ)
    (hstrict : ∀ᵐ x ∂volume.restrict F, W (e x)<W x)
    (hI : Integrable (fun x => W x*f x)) (hJ : Integrable (fun x => W x*sort e F f x))
    (hgain : IntegrableOn (fun x => (W x-W (e x))*max (f (e x)-f x) 0) F)
    (hmax : (∫ x, W x*sort e F f x) ≤ ∫ x, W x*f x) :
    ∀ᵐ x ∂volume.restrict F, f (e x) ≤ f x := by
  have h := weighted_moment_gain e hinvol hF hd hcover W f hI hJ
  have hnon : 0 ≤ᵐ[volume.restrict F] (fun x => (W x-W (e x))*max (f (e x)-f x) 0) :=
    hstrict.mono fun x hx => mul_nonneg (sub_nonneg.mpr hx.le) (le_max_right _ _)
  have he := (integral_eq_zero_iff_of_nonneg_ae hnon hgain).mp
    (le_antisymm (by linarith) (integral_nonneg_of_ae hnon))
  filter_upwards [hstrict,he] with x hx heq
  change (W x-W (e x))*max (f (e x)-f x) 0 = 0 at heq
  have hm := (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr hx.ne')
  exact sub_nonpos.mp (le_trans (le_max_left _ _) hm.le)

noncomputable def mirror (n : Plane) (s : ℝ) : Plane ≃ᵃⁱ[ℝ] Plane :=
  (Submodule.reflection ((ℝ ∙ n)ᗮ)).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.vaddConst (𝕜 := ℝ) ((2*s) • n))

theorem mirror_apply {n : Plane} (hn : ‖n‖=1) (s : ℝ) (x : Plane) :
    mirror n s x = x+(2*(s-⟪n,x⟫)) • n := by
  change ((ℝ ∙ n)ᗮ).reflection x+(2*s) • n=_
  simp only [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,hn]
  module

theorem mirror_coordinate {n : Plane} (hn : ‖n‖=1) (s : ℝ) (x : Plane) :
    ⟪n,mirror n s x⟫ = 2*s-⟪n,x⟫ := by
  rw [mirror_apply hn,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn]
  ring

theorem mirror_involutive {n : Plane} (hn : ‖n‖=1) (s : ℝ) : Involutive (mirror n s) := by
  intro x
  rw [mirror_apply hn s (mirror n s x),mirror_coordinate hn,mirror_apply hn]
  module

theorem mirror_norm_sq {n : Plane} (hn : ‖n‖=1) (s : ℝ) (x : Plane) :
    ‖mirror n s x‖^2-‖x‖^2 = 4*s*(s-⟪n,x⟫) := by
  rw [mirror_apply hn,norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    hn, mul_one,sq_abs,real_inner_comm x n]
  ring

theorem mirror_far_mem {n : Plane} (hn : ‖n‖=1) {K : Set Plane} (hconv : Convex ℝ K)
    (hsym : MapsTo (mirror n 0) K K) {s : ℝ} (hs : 0 < s) {x : Plane} (hx : x ∈ K)
    (hfar : s ≤ ⟪n,x⟫) : mirror n s x ∈ K := by
  let a := ⟪n,x⟫
  have ha : 0 < a := hs.trans_le hfar
  have hcoef : s/a ≤ 1 := (div_le_one ha).2 hfar
  have h := hconv hx (hsym hx) (a := s/a) (b := 1-s/a)
    (div_nonneg hs.le ha.le) (sub_nonneg.mpr hcoef) (by ring)
  rw [mirror_apply hn] at h ⊢
  have he : (s/a) • x+(1-s/a) • (x+(2*(0-a)) • n) = x+(2*(s-a)) • n := by
    rw [smul_add,smul_smul,← add_assoc,← add_smul]
    rw [show s/a+(1-s/a)=1 by ring,one_smul]
    congr 2
    field_simp
    ring
  exact he ▸ h

theorem mirror_gap_conull {n : Plane} (hn : ‖n‖=1) (s : ℝ) :
    ∀ᵐ x : Plane, ⟪n,x⟫ ≠ s := by
  let A := AffineSubspace.mk' (s • n) (LinearMap.ker (InnerProductSpace.toDual ℝ Plane n).toLinearMap)
  have heq (x : Plane) : x ∈ A ↔ ⟪n,x⟫ = s := by
    rw [AffineSubspace.mem_mk']
    change ⟪n,x-s • n⟫=0 ↔ _
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn]
    simp [sub_eq_zero]
  have htop : A ≠ ⊤ := by
    intro h
    have hmem : (s+1) • n ∈ A := h ▸ AffineSubspace.mem_top ℝ _ _
    have hcontra := (heq _).mp hmem
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hn] at hcontra
    linarith
  have hz := Measure.addHaar_affineSubspace volume A htop
  have hz' : ∀ᵐ x ∂(volume : Measure Plane), x ∉ A := ae_iff.mpr (by simpa using hz)
  exact hz'.mono fun x hx hh => hx ((heq x).mpr hh)

theorem mirror_halves {n : Plane} (hn : ‖n‖=1) (s : ℝ) :
    let F := {x : Plane | ⟪n,x⟫ < s}
    MeasurableSet F ∧ Disjoint F (mirror n s '' F) ∧ ∀ᵐ x, x ∈ F ∪ mirror n s '' F := by
  let F := {x : Plane | ⟪n,x⟫ < s}
  have hmem (x) : x ∈ mirror n s '' F ↔ s<⟪n,x⟫ := by
    constructor
    · rintro ⟨y,hy,rfl⟩
      change ⟪n,y⟫<s at hy
      rw [mirror_coordinate hn]
      linarith
    · intro hx
      refine ⟨mirror n s x,?_,mirror_involutive hn s x⟩
      change ⟪n,mirror n s x⟫<s
      rw [mirror_coordinate hn]; linarith
  refine ⟨measurableSet_lt (continuous_const.inner continuous_id).measurable measurable_const,?_,?_⟩
  · exact disjoint_left.mpr fun x hx h => (hmem x |>.mp h).not_gt hx
  · filter_upwards [mirror_gap_conull hn s] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · exact Or.inl h
    · exact Or.inr ((hmem x).mpr h)

theorem strict_radial_weight {n : Plane} (hn : ‖n‖=1) {s : ℝ} (hs : 0 < s)
    {x : Plane} (hx : ⟪n,x⟫ < s) :
    -‖mirror n s x‖^2 < -‖x‖^2 := by
  have h := mirror_norm_sq hn s x
  linarith [mul_pos (mul_pos (by norm_num : (0:ℝ)<4) hs) (sub_pos.mpr hx)]

theorem measurable_sort (e : Plane ≃ᵃⁱ[ℝ] Plane) {F : Set Plane} (hF : MeasurableSet F)
    {f : Plane → ℝ} (hf : Measurable f) : Measurable (sort e F f) := by
  classical
  exact (hf.max (hf.comp e.continuous.measurable)).piecewise hF (hf.min (hf.comp e.continuous.measurable))

theorem sort_integral (e : Plane ≃ᵃⁱ[ℝ] Plane) (hinvol : Involutive e)
    {F : Set Plane} (hF : MeasurableSet F) (hd : Disjoint F (e '' F))
    (hcover : ∀ᵐ x, x ∈ F ∪ e '' F) {φ : ℝ → ℝ} (g : Plane → ℝ)
    (hg : Measurable g) (hφ : Measurable φ) (hi : Integrable (fun x => φ (g x))) :
    (∫ x, φ (sort e F g x)) = ∫ x, φ (g x) := by
  have hcomp := ((rigid_measurePreserving e).integrable_comp_emb e.toHomeomorph.measurableEmbedding).mpr hi
  have hi' : Integrable (fun x => φ (sort e F g x)) := (hi.norm.add hcomp.norm).mono'
    (hφ.comp (measurable_sort e hF hg)).aestronglyMeasurable (by
      filter_upwards with x
      change ‖φ (sort e F g x)‖ ≤ ‖φ (g x)‖+‖φ (g (e x))‖
      by_cases hx : x ∈ F <;> rcases le_total (g x) (g (e x)) with h | h <;>
        simp [sort,hx,h])
  rw [split_reflection e hF hd hcover _ hi',split_reflection e hF hd hcover _ hi]
  apply setIntegral_congr_fun hF
  intro x hx
  have hex : e x ∉ F := fun hf => disjoint_left.mp hd hf (mem_image_of_mem _ hx)
  rcases le_total (g x) (g (e x)) with h | h <;> simp [sort,hx,hex,hinvol x,h,add_comm]

end BlaschkeLebesgue.Polarization

end

section

open Set Filter Function Metric MeasureTheory Topology

open scoped RealInnerProductSpace ContDiff

open OMA.S_arxiv_2011_07244

namespace BlaschkeLebesgue.Polarization

noncomputable def rise (ε y : ℝ) : ℝ := Real.smoothTransition ((y-ε)/ε)

noncomputable def clip (ε t : ℝ) : ℝ := ∫ y in ε..t, rise ε y

theorem smooth_rise (ε : ℝ) : ContDiff ℝ ∞ (rise ε) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem clip_deriv (ε t : ℝ) : HasDerivAt (clip ε) (rise ε t) t := by
  have hc := (smooth_rise ε).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable ..)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem smooth_clip (ε : ℝ) : ContDiff ℝ ∞ (clip ε) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (clip_deriv ε x).differentiableAt,?_⟩
  simpa only [funext (fun x => (clip_deriv ε x).deriv)] using smooth_rise ε

theorem clip_zero {ε t : ℝ} (hε : 0 < ε) (ht : t ≤ ε) : clip ε t=0 := by
  have h : (∫ y in ε..t, rise ε y) = ∫ _y in ε..t, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_ge ht] at hy
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.2) hε.le)
  simpa [clip] using h

theorem clip_bounds {ε : ℝ} (hε : 0<ε) (t : ℝ) :
    0 ≤ clip ε t ∧ clip ε t ≤ max 0 t ∧ max 0 t-2*ε ≤ clip ε t := by
  by_cases ht : t ≤ ε
  · rw [clip_zero hε ht]
    exact ⟨le_rfl,le_max_left _ _,by rcases le_total 0 t with h | h <;> simp [h] <;> linarith⟩
  have he : ε ≤ t := le_of_not_ge ht
  have ht0 := hε.le.trans he
  have hcont := (smooth_rise ε).continuous
  have hpos : 0 ≤ clip ε t := intervalIntegral.integral_nonneg_of_forall he fun _ => Real.smoothTransition.nonneg _
  have hupper : clip ε t ≤ ∫ _y in ε..t, (1:ℝ) :=
    intervalIntegral.integral_mono_on he (hcont.intervalIntegrable ..) (continuous_const.intervalIntegrable ..)
      (fun _ _ => Real.smoothTransition.le_one _)
  rw [max_eq_right ht0]
  refine ⟨hpos,by simp at hupper; linarith,?_⟩
  by_cases h2 : t ≤ 2*ε
  · linarith
  have h2' := le_of_not_ge h2
  have hconst : (∫ y in 2*ε..t, rise ε y) = ∫ _y in 2*ε..t, (1:ℝ) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le h2'] at hy
    exact Real.smoothTransition.one_of_one_le ((one_le_div hε).mpr (by linarith [hy.1]))
  have hfirst : 0 ≤ clip ε (2*ε) := intervalIntegral.integral_nonneg_of_forall
    (by linarith) fun _ => Real.smoothTransition.nonneg _
  rw [clip,←intervalIntegral.integral_add_adjacent_intervals (b := 2*ε)
    (hcont.intervalIntegrable ..) (hcont.intervalIntegrable ..),hconst]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  change 0 ≤ ∫ y in ε..2*ε,rise ε y at hfirst
  linarith

noncomputable def smoothSort (n : Plane) (s ε : ℝ) (f : Plane → ℝ) (x : Plane) : ℝ :=
  if ⟪n,x⟫<s then f x+clip ε (f (mirror n s x)-f x) else f x-clip ε (f x-f (mirror n s x))

theorem smooth_sort {n : Plane} (hn : ‖n‖=1) (s : ℝ) {ε : ℝ} (hε : 0<ε)
    (f : Plane → ℝ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (smoothSort n s ε f) := by
  let e := mirror n s
  have hg := hf.comp e.toAffineIsometry.toContinuousAffineMap.contDiff
  have hlow := hf.add ((smooth_clip ε).comp (hg.sub hf))
  have hhigh := hf.sub ((smooth_clip ε).comp (hf.sub hg))
  have hc : Continuous (fun x : Plane => ⟪n,x⟫) := continuous_const.inner continuous_id
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rcases lt_trichotomy ⟪n,x⟫ s with hx | hx | hx
  · apply hlow.contDiffAt.congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually_lt_const hx] with y hy
    exact if_pos hy
  · have hx' : e x=x := by simp [e,mirror_apply hn,hx]
    have hh : ContinuousAt (fun y => |f (e y)-f y|) x := (hg.continuous.sub hf.continuous).abs.continuousAt
    have he := hh.eventually_lt_const (show |f (e x)-f x|<ε by simpa [hx'] using hε)
    apply (hf.contDiffAt).congr_of_eventuallyEq
    filter_upwards [he] with y hy
    have hl := (abs_lt.mp hy).2.le
    have hr : f y-f (e y) ≤ ε := by linarith [(abs_lt.mp hy).1]
    by_cases hz : ⟪n,y⟫<s
    · simp only [smoothSort, if_pos hz, show clip ε (f (mirror n s y)-f y)=0 from clip_zero hε hl, add_zero]
    · simp only [smoothSort, if_neg hz, show clip ε (f y-f (mirror n s y))=0 from clip_zero hε hr, sub_zero]
  · apply hhigh.contDiffAt.congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually_const_lt hx] with y hy
    exact if_neg hy.not_gt

theorem smoothSort_nonneg {n : Plane} (s : ℝ) {ε : ℝ} (hε : 0<ε)
    {f : Plane → ℝ} (hf : ∀ x, 0 ≤ f x) (x : Plane) : 0 ≤ smoothSort n s ε f x := by
  unfold smoothSort
  split_ifs
  · exact add_nonneg (hf _) (clip_bounds hε _).1
  · have h := (clip_bounds hε (f x-f (mirror n s x))).2.1
    rcases le_total (f x) (f (mirror n s x)) with hh | hh
    · rw [max_eq_left (sub_nonpos.mpr hh)] at h
      linarith [hf x]
    · rw [max_eq_right (sub_nonneg.mpr hh)] at h
      linarith [hf (mirror n s x)]

theorem smoothSort_error (n : Plane) (s : ℝ) {ε : ℝ} (hε : 0<ε)
    (f : Plane → ℝ) (x : Plane) :
    |smoothSort n s ε f x-sort (mirror n s) {y : Plane | ⟪n,y⟫<s} f x| ≤ 2*ε := by
  have hl := clip_bounds hε (f (mirror n s x)-f x)
  have hr := clip_bounds hε (f x-f (mirror n s x))
  simp only [smoothSort,sort,mem_ofPred_eq]
  by_cases hx : ⟪n,x⟫<s <;> rcases le_total (f x) (f (mirror n s x)) with h | h <;>
    simp only [hx,if_true,if_false,max_eq_left h,max_eq_right h,min_eq_left h,min_eq_right h,
      max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)] at * <;>
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem smoothSort_carrier {n : Plane} (hn : ‖n‖=1) {s : ℝ} (hs : 0<s) {K : Set Plane}
    (hconv : Convex ℝ K) (hsym : MapsTo (mirror n 0) K K) {f : Plane → ℝ}
    (hnon : ∀ x, 0 ≤ f x) (hc : HasCompactSupport f) (hin : tsupport f ⊆ interior K) :
    ∃ S : Set Plane, IsCompact S ∧ S ⊆ interior K ∧
      (∀ ε : ℝ, 0<ε → tsupport (smoothSort n s ε f) ⊆ S) ∧
      tsupport (sort (mirror n s) {y : Plane | ⟪n,y⟫<s} f) ⊆ S := by
  let e := mirror n s
  let far := {x : Plane | s ≤ ⟪n,x⟫}
  let C := tsupport f ∪ e '' (tsupport f ∩ far)
  have hcl : IsClosed far := isClosed_le continuous_const (continuous_const.inner continuous_id)
  have hC : IsCompact C := hc.union ((hc.inter_right hcl).image e.continuous)
  have hSymInt : MapsTo (mirror n 0) (interior K) (interior K) := by
    have him : mirror n 0 '' interior K ⊆ K := (hsym.mono_left interior_subset).image_subset
    intro x hx
    exact interior_maximal him ((mirror n 0).toHomeomorph.isOpenMap _ isOpen_interior) ⟨x,hx,rfl⟩
  have hCin : C ⊆ interior K := by
    refine union_subset hin ?_
    rintro _ ⟨x,⟨hx,hfar⟩,rfl⟩
    exact mirror_far_mem hn hconv.interior hSymInt hs (hin hx) hfar
  have outside {x : Plane} (hx : x ∉ C) : f x=0 ∧ (⟪n,x⟫<s → f (e x)=0) := by
    refine ⟨image_eq_zero_of_notMem_tsupport (fun h => hx (Or.inl h)),?_⟩
    intro hxl
    apply image_eq_zero_of_notMem_tsupport
    intro he
    apply hx
    refine Or.inr ⟨e x,⟨he,?_⟩,mirror_involutive hn s x⟩
    change s ≤ ⟪n,mirror n s x⟫
    rw [mirror_coordinate hn]; linarith
  refine ⟨C,hC,hCin,?_,?_⟩
  · intro ε hε
    apply closure_minimal _ hC.isClosed
    intro x hx
    by_contra hout
    obtain ⟨hzero,hnear⟩ := outside hout
    apply hx
    by_cases hxl : ⟪n,x⟫<s
    · simp [smoothSort,hxl,hzero,show f (mirror n s x)=0 from hnear hxl,clip_zero hε hε.le]
    · have hz : f x-f (e x) ≤ ε := by linarith [hnon (e x)]
      rw [smoothSort,if_neg hxl,clip_zero hε hz,sub_zero,hzero]
  · apply closure_minimal _ hC.isClosed
    intro x hx
    by_contra hout
    obtain ⟨hzero,hnear⟩ := outside hout
    apply hx
    by_cases hxl : ⟪n,x⟫<s
    · simp [sort,hxl,hzero,show f (mirror n s x)=0 from hnear hxl]
    · simp [sort,hxl,hzero,hnon]

private theorem pair_energy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p k : ℝ} (hp : 1 ≤ p) (hk : 0 ≤ k) (hk1 : k ≤ 1) (A B : E) :
    ‖(1-k) • A+k • B‖^p+‖k • A+(1-k) • B‖^p ≤ ‖A‖^p+‖B‖^p := by
  have one_side {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+b=1) :
      ‖a • A+b • B‖^p ≤ a*‖A‖^p+b*‖B‖^p := by
    have hN := norm_add_le (a • A) (b • B)
    rw [norm_smul_of_nonneg ha,norm_smul_of_nonneg hb] at hN
    exact (Real.rpow_le_rpow (norm_nonneg _) hN (by linarith)).trans
      ((convexOn_rpow hp).2 (norm_nonneg A) (norm_nonneg B) ha hb ht)
  have h1 := one_side (sub_nonneg.mpr hk1) hk (by ring)
  have h2 := one_side hk (sub_nonneg.mpr hk1) (by ring)
  linarith

theorem paired_fderiv {n : Plane} (hn : ‖n‖=1) (s : ℝ) {ε : ℝ} (hε : 0<ε)
    {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) {p : ℝ} (hp : 1 ≤ p)
    {x : Plane} (hx : ⟪n,x⟫<s) :
    ‖fderiv ℝ (smoothSort n s ε f) x‖^p+‖fderiv ℝ (smoothSort n s ε f) (mirror n s x)‖^p ≤
      ‖fderiv ℝ f x‖^p+‖fderiv ℝ f (mirror n s x)‖^p := by
  let e := mirror n s
  let w := smoothSort n s ε f
  let a := f
  let b := f ∘ e
  let A := fderiv ℝ a x
  let B := fderiv ℝ b x
  let k := rise ε (b x-a x)
  have hlow : ∀ᶠ y in 𝓝 x, ⟪n,y⟫<s := (continuous_const.inner continuous_id).continuousAt.eventually_lt_const hx
  have hwl : w =ᶠ[𝓝 x] (fun y => a y+clip ε (b y-a y)) :=
    hlow.mono fun y hy => if_pos hy
  have hwh : (w ∘ e) =ᶠ[𝓝 x] (fun y => b y-clip ε (b y-a y)) := by
    filter_upwards [hlow] with y hy
    have hy' : ¬⟪n,e y⟫<s := by rw [show ⟪n,e y⟫=2*s-⟪n,y⟫ from mirror_coordinate hn s y]; linarith
    simp only [Function.comp_apply,w,smoothSort,if_neg hy',e,mirror_involutive hn s y,a,b]
  have ha : HasFDerivAt a A x := ((hf.differentiable (by simp)).differentiableAt).hasFDerivAt
  have hb : HasFDerivAt b B x := (((hf.comp e.toAffineIsometry.toContinuousAffineMap.contDiff).differentiable
    (by simp)).differentiableAt).hasFDerivAt
  have hβ := (clip_deriv ε (b x-a x)).comp_hasFDerivAt x (hb.fun_sub ha)
  have h1 : fderiv ℝ w x=(1-k) • A+k • B := by
    have he := (ha.fun_add hβ).fderiv
    simp only [Function.comp_def] at he
    rw [hwl.fderiv_eq,he]
    dsimp only [k]
    module
  have h2 : fderiv ℝ (w ∘ e) x=k • A+(1-k) • B := by
    have he := (hb.fun_sub hβ).fderiv
    simp only [Function.comp_def] at he
    rw [hwh.fderiv_eq,he]
    dsimp only [k]
    module
  have hwu := BlaschkeLebesgue.Caps.rigid_fderiv_norm e (smooth_sort hn s hε f hf) x
  have hbu := BlaschkeLebesgue.Caps.rigid_fderiv_norm e hf x
  change ‖fderiv ℝ w x‖^p+‖fderiv ℝ w (e x)‖^p ≤ ‖A‖^p+‖fderiv ℝ f (e x)‖^p
  rw [←hwu,←hbu,h1,h2]
  exact pair_energy hp (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) A B

set_option maxHeartbeats 1200000 in
theorem smoothSort_energy {n : Plane} (hn : ‖n‖=1) (s : ℝ) {ε : ℝ} (hε : 0<ε)
    {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hwc : HasCompactSupport (smoothSort n s ε f)) {p : ℝ} (hp : 1 ≤ p) :
    (∫ x, ‖fderiv ℝ (smoothSort n s ε f) x‖^p) ≤ ∫ x, ‖fderiv ℝ f x‖^p := by
  let F := {x : Plane | ⟪n,x⟫<s}
  let e := mirror n s
  let w := smoothSort n s ε f
  have hp0 : 0<p := by linarith
  have hi (g : Plane → ℝ) (h : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
      Integrable (fun x => ‖fderiv ℝ g x‖^p) :=
    ((h.continuous_fderiv (by simp)).norm.rpow_const (fun _ => Or.inr hp0.le)).integrable_of_hasCompactSupport
      ((hc.fderiv ℝ).norm.comp_left (g := (·^p)) (by simp [Real.zero_rpow hp0.ne']))
  have hw := hi w (smooth_sort hn s hε f hf) hwc
  have hf' := hi f hf hc
  obtain ⟨hF,hd,hcover⟩ := mirror_halves hn s
  have hmirror := (BlaschkeLebesgue.Caps.rigid_measurePreserving e).integrable_comp_emb
    e.toHomeomorph.measurableEmbedding (g := fun x => ‖fderiv ℝ f x‖^p)
  have hmirror' := (BlaschkeLebesgue.Caps.rigid_measurePreserving e).integrable_comp_emb
    e.toHomeomorph.measurableEmbedding (g := fun x => ‖fderiv ℝ w x‖^p)
  rw [split_reflection e hF hd hcover _ hw,split_reflection e hF hd hcover _ hf']
  apply integral_mono_ae (hw.add (hmirror'.mpr hw)).integrableOn (hf'.add (hmirror.mpr hf')).integrableOn
  filter_upwards [ae_restrict_mem (μ := volume) hF] with x hx
  exact paired_fderiv hn s hε hf hp hx

end BlaschkeLebesgue.Polarization

end

section

open Set Metric Filter Function MeasureTheory Topology

open scoped ContDiff ENNReal NNReal RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.TrialMollification BlaschkeLebesgue.ShapeVariation

namespace BlaschkeLebesgue.MixedBoundaryTests

private theorem compact_lp_limit {E : Type*} [NormedAddCommGroup E]
    {S : Set Plane} (hS : IsCompact S) {M p : ℝ} (hM : 0≤M) (hp : 0<p)
    {f : ℕ → Plane → E} (hf : ∀ i, Continuous (f i)) (hb : ∀ i x, ‖f i x‖ ≤ M)
    (hs : ∀ i, tsupport (f i) ⊆ S) {u : Plane → E}
    (ht : ∀ᵐ x, Tendsto (fun i => f i x) atTop (𝓝 (u x))) :
    MemLp u (ENNReal.ofReal p) volume ∧
      Tendsto (fun i => lpNorm (f i-u) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  let q := ENNReal.ofReal p
  let b := S.indicator (fun _ => M)
  have hm : MemLp b q volume := memLp_indicator_const q hS.measurableSet M (Or.inr hS.measure_lt_top.ne)
  have hb' (i x) : ‖f i x‖ ≤ b x := by
    by_cases hx : x∈S
    · simpa only [b,indicator_of_mem hx] using hb i x
    · simp only [b,indicator_of_notMem hx,image_eq_zero_of_notMem_tsupport (fun h => hx (hs i h)),norm_zero,le_refl]
  have hum := aestronglyMeasurable_of_tendsto_ae atTop (fun i => (hf i).aestronglyMeasurable) ht
  have hu : ∀ᵐ x, ‖u x‖ ≤ b x := ht.mono fun x hx => le_of_tendsto hx.norm (.of_forall fun i => hb' i x)
  have hbound (i) : ∀ᵐ x, ‖(f i-u) x‖ ≤ 2*b x := hu.mono fun x hx =>
    (norm_sub_le _ _).trans (by linarith [hb' i x])
  have hab (x) : |2*b x| = 2*b x := abs_of_nonneg (mul_nonneg zero_le_two (S.indicator_nonneg (fun _ _ => hM) x))
  have hi : Integrable (fun x => (2*b x)^p) := by
    have h := (hm.const_smul (2:ℝ)).integrable_norm_rpow (by simp [q,hp]) (by simp [q])
    simpa only [q,ENNReal.toReal_ofReal hp.le,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,
      hab] using h
  have hd : Tendsto (fun i => ∫ x, ‖(f i-u) x‖^p) atTop (𝓝 0) := by
    have H := tendsto_integral_of_dominated_convergence (fun x => (2*b x)^p)
      (fun i => (Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable (((hf i).aestronglyMeasurable.sub hum).norm))
      hi (fun i => (hbound i).mono fun x hx => (Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).trans_le
        (Real.rpow_le_rpow (norm_nonneg _) hx hp.le)) (f := fun _ => (0:ℝ))
      (ht.mono fun x hx => by simpa only [Pi.sub_apply,sub_self,norm_zero,Real.zero_rpow hp.ne'] using
        ((hx.sub_const (u x)).norm.rpow_const (p := p) (Or.inr hp.le)))
    simpa only [integral_zero] using H
  refine ⟨hm.mono' hum hu,?_⟩
  have H := hd.rpow_const (p := p⁻¹) (Or.inr (inv_nonneg.mpr hp.le))
  rw [Real.zero_rpow (inv_ne_zero hp.ne')] at H
  apply H.congr
  intro n
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp [hp]) (by simp) ((hf n).aestronglyMeasurable.sub hum),
    ENNReal.toReal_ofReal hp.le]

theorem zeroTrace_of_piecewise {K : Set Plane} {u : Plane → ℝ} {C : ℝ≥0}
    (hlip : LipschitzWith C u) (hc : HasCompactSupport u) (hs : tsupport u ⊆ interior K)
    (hpiece : ∀ᵐ x, ∃ g : Plane → ℝ, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ u =ᶠ[𝓝 x] g)
    {p : ℝ} (hp : 0<p) : ZeroTraceTrial K p u (fderiv ℝ u) := by
  let φ (n : ℕ) : ContDiffBump (0:Plane) := ⟨(1/(n+1:ℝ))/2,1/(n+1:ℝ),by positivity,half_lt_self (by positivity)⟩
  have ht : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let w (n : ℕ) := smooth (φ n) u
  have hw (n) : ContDiff ℝ ∞ (w n) := contDiff_smooth _ hlip.continuous
  let S := cthickening 1 (tsupport u)
  have hS : IsCompact S := hc.isCompact.cthickening
  have hwS (n) : tsupport (w n) ⊆ S := (tsupport_smooth_subset _ _).trans (cthickening_mono (by
    change 1/(n+1:ℝ) ≤ 1
    rw [div_le_iff₀ (by positivity)]
    simp) _)
  have hGrad := compact_lp_limit hS C.coe_nonneg hp (fun n => (hw n).continuous_fderiv (by simp))
    (fun n x => norm_fderiv_le_of_lipschitz ℝ (lipschitz_smooth (φ n) hlip) (x₀ := x))
    (fun n => (tsupport_fderiv_subset ℝ).trans (hwS n))
    (hpiece.mono fun x ⟨g,hg,hc',he⟩ => tendsto_fderiv_smooth ht hg hc' he)
  obtain ⟨M,hM⟩ := hc.isCompact.exists_bound_of_continuousOn hlip.continuous.continuousOn
  have hB (x : Plane) : ‖u x‖ ≤ max M 0 := by
    by_cases hx : x ∈ tsupport u
    · exact (hM x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]; exact le_max_right _ _
  have hVal := compact_lp_limit hS (le_max_right M 0) hp (fun n => (hw n).continuous) (fun n x => by
    simpa [w,smooth] using dist_convolution_le (le_max_right M 0)
      ((φ n).support_normed_eq (μ := volume)).subset (φ n).nonneg_normed (φ n).integral_normed
      hlip.continuous.aestronglyMeasurable (x₀ := x) (z₀ := 0) (fun y _ => by simpa using hB y)) hwS
    (Eventually.of_forall (ContDiffBump.convolution_tendsto_right_of_continuous ht hlip.continuous))
  obtain ⟨δ,hδ,hδs⟩ := hc.isCompact.exists_cthickening_subset_open isOpen_interior hs
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually_lt_const hδ)
  refine ⟨hVal.1,hGrad.1,fun n => w (n+N),fun n => ⟨hw _,(tsupport_smooth_subset _ _).trans
    ((cthickening_mono (hN (n+N) (by omega)).le _).trans hδs)⟩,?_,?_⟩
  · exact hVal.2.comp (tendsto_add_atTop_nat N)
  · exact hGrad.2.comp (tendsto_add_atTop_nat N)

theorem zeroTrace_of_limit {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1 ≤ p)
    {u : ℕ → Plane → ℝ} {G : ℕ → Plane → Plane →L[ℝ] ℝ}
    (h : ∀ i, ZeroTraceTrial K p (u i) (G i))
    {v : Plane → ℝ} {H : Plane → Plane →L[ℝ] ℝ}
    (hv : MemLp v (ENNReal.ofReal p) volume) (hH : MemLp H (ENNReal.ofReal p) volume)
    (hu : Tendsto (fun i => lpNorm (u i-v) (ENNReal.ofReal p) volume) atTop (𝓝 0))
    (hG : Tendsto (fun i => lpNorm (G i-H) (ENNReal.ofReal p) volume) atTop (𝓝 0)) :
    ZeroTraceTrial K p v H := by
  let q := ENNReal.ofReal p
  have hq : 1≤q := ENNReal.one_le_ofReal.mpr hp
  let δ (i : ℕ) : ℝ := 1/(i+1:ℝ)
  have hd (i) : 0<δ i := by dsimp [δ]; positivity
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pick (i) : ∃ f : Plane → ℝ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ interior K ∧
      lpNorm (f-u i) q volume < δ i ∧ lpNorm (fderiv ℝ f-G i) q volume < δ i := by
    obtain ⟨_,_,f,hf,hv',hg'⟩ := h i
    obtain ⟨j,hj⟩ := ((hv'.eventually_lt_const (hd i)).and (hg'.eventually_lt_const (hd i))).exists
    exact ⟨f j,(hf j).1,(hf j).2,hj⟩
  choose f hf hs hv' hg' using pick
  have hc i : HasCompactSupport (f i) := hK.of_isClosed_subset (isClosed_tsupport _) ((hs i).trans interior_subset)
  refine ⟨hv,hH,f,fun i => ⟨hf i,hs i⟩,?_,?_⟩
  · apply squeeze_zero (fun _ => lpNorm_nonneg) (g := fun i => δ i + lpNorm (u i-v) q volume)
    · intro i
      exact (lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub ((hf i).continuous.memLp_of_hasCompactSupport (hc i))
        (h i).1 hq).trans (add_le_add (hv' i).le le_rfl)
    · simpa only [add_zero] using hδ.add hu
  · apply squeeze_zero (fun _ => lpNorm_nonneg) (g := fun i => δ i + lpNorm (G i-H) q volume)
    · intro i
      exact (lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub ((hf i).continuous_fderiv (by simp) |>.memLp_of_hasCompactSupport
        ((hc i).fderiv ℝ)) (h i).2.1 hq).trans (add_le_add (hg' i).le le_rfl)
    · simpa only [add_zero] using hδ.add hG

end BlaschkeLebesgue.MixedBoundaryTests

end

section

open Set Function Metric Filter MeasureTheory Topology

open scoped ContDiff NNReal ENNReal RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.Polarization

namespace BlaschkeLebesgue.MixedBoundaryTests

noncomputable def evenFold (n x : Plane) : Plane :=
  x + (2*max 0 (-⟪n,x⟫)) • n

theorem evenFold_pos {n x : Plane} (h : 0 ≤ ⟪n,x⟫) : evenFold n x=x := by
  simp [evenFold,max_eq_left (neg_nonpos.mpr h)]

theorem evenFold_neg {n x : Plane} (hn : ‖n‖=1) (h : ⟪n,x⟫ ≤ 0) :
    evenFold n x=mirror n 0 x := by
  simp [evenFold,mirror_apply hn,max_eq_right (neg_nonneg.mpr h)]

theorem evenFold_lipschitz (n : Plane) : ∃ C : ℝ≥0, LipschitzWith C (evenFold n) := by
  let N := InnerProductSpace.toDual ℝ Plane n
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight ((2:ℝ) • n)
  have h := LipschitzWith.id.add (L.lipschitz.comp ((-N).lipschitz.const_max 0))
  refine ⟨1+‖L‖₊*‖-N‖₊,?_⟩
  have heq : evenFold n = fun x => id x + (L ∘ fun y => max 0 ((-N) y)) x := by
    funext x
    change x+(2*max 0 (-⟪n,x⟫)) • n=x+(max 0 (-⟪n,x⟫)) • ((2:ℝ) • n)
    rw [smul_smul,mul_comm]
  rw [heq]
  exact h

theorem even_extension {K : Set Plane} {n : Plane} (hn : ‖n‖=1)
    (hsym : MapsTo (mirror n 0) K K) {g : Plane → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g)
    (hkeep : tsupport g ∩ {x : Plane | 0≤⟪n,x⟫} ⊆ interior K) {p : ℝ} (hp : 0<p) :
    ZeroTraceTrial K p (g ∘ evenFold n) (fderiv ℝ (g ∘ evenFold n)) := by
  let E := mirror n 0
  let S := tsupport g ∩ {x : Plane | 0≤⟪n,x⟫}
  have hS : IsCompact S := hc.inter_right (isClosed_le continuous_const (continuous_const.inner continuous_id))
  have him : MapsTo E (interior K) (interior K) := by
    have h := (hsym.mono_left interior_subset).image_subset
    intro x hx
    exact interior_maximal h (E.toHomeomorph.isOpenMap _ isOpen_interior) ⟨x,hx,rfl⟩
  have supports : tsupport (g ∘ evenFold n) ⊆ S ∪ E '' S := by
    apply closure_minimal _ (hS.isClosed.union (hS.image E.continuous).isClosed)
    intro x hx
    change g (evenFold n x)≠0 at hx
    rcases le_total 0 ⟪n,x⟫ with h | h
    · exact Or.inl ⟨subset_tsupport _ (by simpa only [mem_support,evenFold_pos h] using hx),h⟩
    · have hc' : 0 ≤ ⟪n,E x⟫ := by rw [show E=mirror n 0 by rfl,mirror_coordinate hn]; linarith
      exact Or.inr ⟨E x,⟨subset_tsupport _ (by simpa only [mem_support,evenFold_neg hn h,E] using hx),hc'⟩,
        mirror_involutive hn 0 x⟩
  obtain ⟨C,hC⟩ := evenFold_lipschitz n
  obtain ⟨D,hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hg (by simp)
  apply zeroTrace_of_piecewise (hD.comp hC) ((hS.union (hS.image E.continuous)).of_isClosed_subset
    (isClosed_tsupport _) supports) (supports.trans (union_subset hkeep (fun _ ⟨x,hx,he⟩ => he ▸ him (hkeep hx)))) _ hp
  have coord : Continuous (fun x : Plane => ⟪n,x⟫) := continuous_const.inner continuous_id
  filter_upwards [mirror_gap_conull hn 0] with x hx
  rcases lt_or_gt_of_ne hx with h | h
  · refine ⟨g ∘ E,(hg.comp E.toAffineIsometry.toContinuousAffineMap.contDiff).of_le (by simp),
      hc.comp_homeomorph E.toHomeomorph,?_⟩
    filter_upwards [coord.continuousAt.eventually_lt_const h] with y hy
    simp only [Function.comp_apply,evenFold_neg hn hy.le,E]
  · refine ⟨g,hg.of_le (by simp),hc,?_⟩
    filter_upwards [coord.continuousAt.eventually_const_lt h] with y hy
    simp only [Function.comp_apply,evenFold_pos hy.le]

theorem even_gradient {n : Plane} (hn : ‖n‖=1) {g : Plane → ℝ} (hg : Differentiable ℝ g) :
    ∀ᵐ x : Plane, fderiv ℝ (g ∘ evenFold n) x =
      if ⟪n,x⟫<0 then (fderiv ℝ g (mirror n 0 x)).comp
        (mirror n 0).linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap else fderiv ℝ g x := by
  let E := mirror n 0
  have coord : Continuous (fun x : Plane => ⟪n,x⟫) := continuous_const.inner continuous_id
  filter_upwards [mirror_gap_conull hn 0] with x hx
  rcases lt_or_gt_of_ne hx with h | h
  · have he : g ∘ evenFold n =ᶠ[𝓝 x] g ∘ E := by
      filter_upwards [coord.continuousAt.eventually_lt_const h] with y hy
      simp only [Function.comp_apply,evenFold_neg hn hy.le,E]
    rw [if_pos h,he.fderiv_eq]
    exact ((hg _).hasFDerivAt.comp x (E.toAffineIsometry.toContinuousAffineMap.hasFDerivAt)).fderiv
  · have he : g ∘ evenFold n =ᶠ[𝓝 x] g := by
      filter_upwards [coord.continuousAt.eventually_const_lt h] with y hy
      simp only [Function.comp_apply,evenFold_pos hy.le]
    rw [if_neg h.not_gt,he.fderiv_eq]

theorem smooth_half_test {e : Plane ≃ᵃⁱ[ℝ] Plane} {φ : Plane → ℝ} (hφ : Continuous φ)
    (hfix : ∀ x, φ x=0 → e x=x) {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    {J : ℝ × ℝ → ℝ} (hJ : ContDiff ℝ ∞ J) {δ : ℝ} (hδ : 0<δ)
    (hflat : ∀ a b, |b-a| ≤ δ → J (a,b)=0) :
    ContDiff ℝ ∞ (fun x => if 0<φ x then J (f x,f (e x)) else 0) := by
  have hg := hJ.comp (hf.prodMk (hf.comp e.toAffineIsometry.toContinuousAffineMap.contDiff))
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rcases lt_trichotomy 0 (φ x) with h | h | h
  · apply hg.contDiffAt.congr_of_eventuallyEq
    filter_upwards [hφ.continuousAt.eventually_const_lt h] with y hy using if_pos hy
  · have he : e x=x := hfix x h.symm
    have hc : Continuous (fun y => |f (e y)-f y|) := ((hf.continuous.comp e.continuous).sub hf.continuous).abs
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually_lt_const (show |f (e x)-f x|<δ by simpa [he] using hδ)] with y hy
    split_ifs
    · exact hflat _ _ hy.le
    · rfl
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hφ.continuousAt.eventually_lt_const h] with y hy using if_neg hy.not_gt

end BlaschkeLebesgue.MixedBoundaryTests

end

section

open Set Function Metric Filter MeasureTheory Topology

open scoped ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.Caps BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.Polarization

open BlaschkeLebesgue.ComparisonCells BlaschkeLebesgue.CircleReflection

open BlaschkeLebesgue.CircularHexagons BlaschkeLebesgue.CircularSectors

namespace BlaschkeLebesgue.MixedBoundaryTests

structure Cell (K : Set Plane) where
  a : Plane
  b : Plane
  q : Plane
  c : Plane
  independent : LinearIndependent ℝ ![a-q,b-q]
  fixed_q : bisect a b q=q
  fixed_c : bisect a b c=c
  body_inside : interior K ⊆ ball c 1
  cone_inside : chordCone q a b ∩ ball c 1 ⊆ interior K

noncomputable def actualCell {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r≤1/2)
    {u : Fin 3→Plane} (hu : IsEquilateralFrame u) (i : Side) : Cell (circularHexagon r u) where
  a := (1-r) • u i.val.1
  b := (-r) • u i.val.2
  q := axisPoint r (u i.val.1)
  c := sideCenter r u i
  independent := independent_axes hlo hhi hu i
  fixed_q := (side_reflection hlo hhi hu i).2.2.1
  fixed_c := (side_reflection hlo hhi hu i).2.2.2.1
  body_inside := by rw [hexagon_interior_eq_balls hlo hhi hu]; exact iInter_subset _ i
  cone_inside := chordCone_inside hlo hhi hu i

namespace Cell

variable {K : Set Plane} (D : Cell K)

noncomputable def X (i : Fin 2) (x : Plane) : ℝ := coeff D.independent i (x-D.q)

noncomputable abbrev E := bisect D.a D.b

theorem smooth_X (i : Fin 2) : ContDiff ℝ ∞ (D.X i) :=
  (coeff D.independent i).contDiff.comp (contDiff_id.sub contDiff_const)

noncomputable def halfTest (i : Fin 2) (J : ℝ×ℝ→ℝ) (f : Plane→ℝ) (x : Plane) : ℝ :=
  if D.X i x < D.X (1-i) x then J (f x,f (D.E x)) else 0

theorem halfTest_smooth (i : Fin 2) {J : ℝ×ℝ→ℝ} (hJ : ContDiff ℝ ∞ J)
    {δ : ℝ} (hδ : 0<δ) (hflat : ∀ a b, |b-a|≤δ → J (a,b)=0)
    {f : Plane→ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (D.halfTest i J f) := by
  have hx (x) : D.X (1-i) x-D.X i x=0 → D.E x=x := by
    intro he
    apply coeff_equal_fixed D.independent D.fixed_q
    fin_cases i <;> change _-_ = 0 at he
    · exact (sub_eq_zero.mp he).symm
    · exact sub_eq_zero.mp he
  change ContDiff ℝ ∞ (fun x => if D.X i x < D.X (1-i) x then J (f x,f (D.E x)) else 0)
  simpa only [Pi.sub_apply,sub_pos] using smooth_half_test
    ((D.smooth_X (1-i)).continuous.sub (D.smooth_X i).continuous) hx hf hJ hδ hflat

private theorem support_disk {f : Plane→ℝ} (hc : HasCompactSupport f) (hs : tsupport f ⊆ interior K) :
    let S := tsupport f ∪ D.E ⁻¹' tsupport f
    IsCompact S ∧ S ⊆ ball D.c 1 := by
  refine ⟨hc.union (D.E.toHomeomorph.isCompact_preimage.mpr hc),?_⟩
  apply union_subset (hs.trans D.body_inside)
  intro x hx
  have hd := D.body_inside (hs hx)
  change dist (D.E x) D.c<1 at hd
  rwa [← D.fixed_c,D.E.dist_map] at hd

private theorem halfTest_support (i : Fin 2) {f : Plane→ℝ} {J : ℝ×ℝ→ℝ} (h0 : J (0,0)=0) :
    tsupport (D.halfTest i J f) ⊆ (tsupport f ∪ D.E ⁻¹' tsupport f) ∩
      {x | D.X i x ≤ D.X (1-i) x} := by
  apply closure_minimal _
    (((isClosed_tsupport _).union ((isClosed_tsupport _).preimage D.E.continuous)).inter
      (isClosed_le (D.smooth_X i).continuous (D.smooth_X (1-i)).continuous))
  rintro x hx
  change (if D.X i x < D.X (1-i) x then J (f x,f (D.E x)) else 0) ≠ 0 at hx
  split_ifs at hx with h
  · refine ⟨?_,h.le⟩
    by_contra! ho
    have h1 : x∉tsupport f := fun hz => ho (Or.inl hz)
    have h2 : D.E x∉tsupport f := fun hz => ho (Or.inr hz)
    exact hx (by rw [image_eq_zero_of_notMem_tsupport h1,image_eq_zero_of_notMem_tsupport h2,h0])
  · exact False.elim (hx rfl)

theorem signed_test {J : ℝ×ℝ→ℝ} (hJ : ContDiff ℝ ∞ J) {δ : ℝ} (hδ : 0<δ)
    (hflat : ∀ a b, |b-a|≤δ → J (a,b)=0) {f : Plane→ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ interior K)
    {χ : ℝ→ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ0 : ∀ t≤0, χ t=0) :
    let v := fun x => χ (D.X 0 x)*D.halfTest 0 J f x
    ContDiff ℝ ∞ v ∧ tsupport v ⊆ interior K := by
  let v := fun x => χ (D.X 0 x)*D.halfTest 0 J f x
  have h0 := hflat 0 0 (by simpa using hδ.le)
  have hS := D.support_disk hc hs
  have hH := D.halfTest_support 0 h0 (f := f)
  refine ⟨(hχ.comp (D.smooth_X 0)).mul (D.halfTest_smooth 0 hJ hδ hflat hf),?_⟩
  have hv : tsupport v ⊆ {x | 0 ≤ D.X 0 x} := by
    apply closure_minimal _ (isClosed_le continuous_const (D.smooth_X 0).continuous)
    intro x hx
    change 0≤D.X 0 x
    by_contra! hx'
    change χ (D.X 0 x)*D.halfTest 0 J f x ≠ 0 at hx
    exact hx (by rw [hχ0 _ hx'.le,zero_mul])
  intro x hx
  have hh : x∈tsupport (D.halfTest 0 J f) := tsupport_mul_subset_right hx
  have hB : x∈innerCone D.q D.a D.b := (mem_inner_iff D.independent).mpr ⟨hv hx,(hH hh).2⟩
  exact D.cone_inside ⟨half_subset_cone _ _ _ hB,hS.2 (hH hh).1⟩

theorem even_test {J : ℝ×ℝ→ℝ} (hJ : ContDiff ℝ ∞ J) {δ : ℝ} (hδ : 0<δ)
    (hflat : ∀ a b, |b-a|≤δ → J (a,b)=0) {f : Plane→ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ interior K) {n : Plane} (hn : ‖n‖=1)
    (hsym : MapsTo (mirror n 0) K K) (hside : ∀ x, 0≤⟪n,x⟫ → 0≤D.X 1 x) {p : ℝ} (hp : 0<p) :
    let v := D.halfTest 1 J f ∘ evenFold n
    ZeroTraceTrial K p v (fderiv ℝ v) := by
  have h0 := hflat 0 0 (by simpa using hδ.le)
  have hS := D.support_disk hc hs
  have hH := D.halfTest_support 1 h0 (f := f)
  apply even_extension hn hsym (D.halfTest_smooth 1 hJ hδ hflat hf)
    (hS.1.of_isClosed_subset (isClosed_tsupport _) (hH.trans inter_subset_left)) _ hp
  rintro x ⟨hx,hnx⟩
  have hh := hH hx
  have ht := hside x hnx
  have hs' : D.X 1 x ≤ D.X 0 x := hh.2
  exact D.cone_inside ⟨⟨_,_,ht.trans hs',ht,coord_expansion D.independent x⟩,hS.2 hh.1⟩

end Cell

end BlaschkeLebesgue.MixedBoundaryTests

end

section

open Set Filter Function MeasureTheory Topology

open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.Caps

namespace BlaschkeLebesgue.MixedBoundaryTests

structure Strong {V : Type} [NormedAddCommGroup V] (p : ℝ) (f : ℕ → Plane → V) (v : Plane → V) : Prop where
  seq_mem : ∀ i, MemLp (f i) (ENNReal.ofReal p) volume
  mem : MemLp v (ENNReal.ofReal p) volume
  lim : Tendsto (fun i => lpNorm (f i-v) (ENNReal.ofReal p) volume) atTop (𝓝 0)

namespace Strong

variable {V W : Type} [NormedAddCommGroup V] [NormedAddCommGroup W]

variable {p : ℝ} {f : ℕ → Plane → V} {v : Plane → V}

theorem subseq (h : Strong p f v) {σ : ℕ→ℕ} (hσ : StrictMono σ) :
    Strong p (fun i => f (σ i)) v := ⟨fun i => h.seq_mem (σ i),h.mem,h.lim.comp hσ.tendsto_atTop⟩

theorem add {g : ℕ → Plane → V} {w : Plane → V} (h : Strong p f v) (k : Strong p g w) (hp : 1≤p) :
    Strong p (fun i => f i+g i) (v+w) := by
  refine ⟨fun i => (h.seq_mem i).add (k.seq_mem i),h.mem.add k.mem,?_⟩
  apply squeeze_zero (fun _ => lpNorm_nonneg) _ (by simpa only [add_zero] using h.lim.add k.lim)
  intro i
  rw [show f i+g i-(v+w)=(f i-v)+(g i-w) by abel]
  exact lpNorm_add_le ((h.seq_mem i).sub h.mem) (ENNReal.one_le_ofReal.mpr hp)

theorem rigid (h : Strong p f v) (e : Plane ≃ᵃⁱ[ℝ] Plane) :
    Strong p (fun i => f i ∘ e) (v ∘ e) := by
  have he := rigid_measurePreserving e
  refine ⟨fun i => (h.seq_mem i).comp_measurePreserving he,h.mem.comp_measurePreserving he,?_⟩
  apply h.lim.congr
  intro i
  have hd := (h.seq_mem i).sub h.mem
  change lpNorm (f i-v) _ volume = lpNorm ((f i-v) ∘ e) _ volume
  rw [←toReal_eLpNorm hd.1,←toReal_eLpNorm (hd.comp_measurePreserving he).1,eLpNorm_comp_measurePreserving hd.1 he]

theorem field (h : Strong p f v) (A : Plane → V → W) {C : ℝ} (hC : 0≤C)
    (h0 : ∀ x, A x 0=0) (hB : ∀ x a b, ‖A x a-A x b‖ ≤ C*‖a-b‖)
    (hm : ∀ (g : Plane→V), AEStronglyMeasurable g volume → AEStronglyMeasurable (fun x => A x (g x)) volume) :
    Strong p (fun i x => A x (f i x)) (fun x => A x (v x)) := by
  have hM {g : Plane→V} (hg : MemLp g (ENNReal.ofReal p) volume) :
      MemLp (fun x => A x (g x)) (ENNReal.ofReal p) volume := hg.of_le_mul (hm _ hg.1)
    (.of_forall fun x => by simpa only [h0,sub_zero] using hB x (g x) 0)
  refine ⟨fun i => hM (h.seq_mem i),hM h.mem,?_⟩
  apply squeeze_zero (fun _ => lpNorm_nonneg) _ (by simpa only [mul_zero] using h.lim.const_mul C)
  intro i
  exact norm_control hC ((h.seq_mem i).sub h.mem) ((hM (h.seq_mem i)).sub (hM h.mem)).1
    (.of_forall fun x => hB x (f i x) (v x))

theorem comp [NormedSpace ℝ V] [NormedSpace ℝ W] (h : Strong p f v)
    (A : V →L[ℝ] W) : Strong p (fun i => A ∘ f i) (A ∘ v) :=
  h.field (fun _ => A) (norm_nonneg _) (fun _ => A.map_zero) (fun _ a b => by
    rw [←map_sub]; exact A.le_opNorm _) (fun _ hg => A.continuous.comp_aestronglyMeasurable hg)

theorem lipschitz (h : Strong p f v) {A : V→W} {C : ℝ≥0} (hA : LipschitzWith C A) (h0 : A 0=0) :
    Strong p (fun i => A ∘ f i) (A ∘ v) :=
  h.field (fun _ => A) C.coe_nonneg (fun _ => h0) (fun _ a b => by
    simpa only [←dist_eq_norm] using hA.dist_le_mul a b)
    (fun _ hg => hA.continuous.comp_aestronglyMeasurable hg)

theorem pair [NormedSpace ℝ V] [NormedSpace ℝ W] {g : ℕ → Plane → W} {w : Plane → W}
    (h : Strong p f v) (k : Strong p g w) (hp : 1≤p) :
    Strong p (fun i x => (f i x,g i x)) (fun x => (v x,w x)) := by
  have H := (h.comp (ContinuousLinearMap.inl ℝ V W)).add (k.comp (ContinuousLinearMap.inr ℝ V W)) hp
  simpa only [Function.comp_def,ContinuousLinearMap.inl_apply,ContinuousLinearMap.inr_apply,
    Pi.add_def,Prod.mk_add_mk,add_zero,zero_add] using H

theorem indicator (h : Strong p f v) {S : Set Plane} (hS : MeasurableSet S) :
    Strong p (fun i => S.indicator (f i)) (S.indicator v) := by
  classical
  apply h.field (fun x a => if x∈S then a else 0) zero_le_one (by simp)
  · intro x a b
    by_cases hx : x∈S <;> simp [hx]
  · intro g hg
    exact hg.indicator hS

theorem weight [NormedSpace ℝ V] (h : Strong p f v) (hp : 1≤p)
    {a : ℕ → Plane → ℝ} {b : Plane→ℝ} (ha : ∀ i, AEStronglyMeasurable (a i) volume)
    (hb : AEStronglyMeasurable b volume) {C : ℝ} (hC : 0≤C) (hB : ∀ i x, ‖a i x‖ ≤ C)
    (hB' : ∀ x, ‖b x‖ ≤ C) (ht : ∀ᵐ x, Tendsto (fun i => a i x) atTop (𝓝 (b x))) :
    Strong p (fun i => a i • f i) (b • v) := by
  have hm {c : Plane→ℝ} {g : Plane→V} (hc : AEStronglyMeasurable c volume) (hg : MemLp g (ENNReal.ofReal p) volume)
      (hbound : ∀ x, ‖c x‖≤C) : MemLp (c • g) (ENNReal.ofReal p) volume :=
    hg.of_le_mul (hc.smul hg.1) (.of_forall fun x => by
      change ‖c x • g x‖ ≤ C*‖g x‖
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _))
  have rem := small_scalar (zero_lt_one.trans_le hp) (fun i x => a i x-b x) (fun i => (ha i).sub hb)
    (fun i x => (norm_sub_le _ _).trans (add_le_add (hB i x) (hB' x)))
    (ht.mono fun x hx => by simpa only [sub_self] using hx.sub_const (b x)) v h.mem
  refine ⟨fun i => hm (ha i) (h.seq_mem i) (hB i),hm hb h.mem hB',?_⟩
  apply squeeze_zero (fun _ => lpNorm_nonneg) (g := fun i =>
    C*lpNorm (f i-v) (ENNReal.ofReal p) volume + lpNorm ((a i-b) • v) (ENNReal.ofReal p) volume)
  · intro i
    have hleft := hm (ha i) ((h.seq_mem i).sub h.mem) (hB i)
    rw [show a i • f i - b • v = a i • (f i-v)+(a i-b) • v by rw [smul_sub,sub_smul]; abel]
    refine (lpNorm_add_le hleft (ENNReal.one_le_ofReal.mpr hp)).trans (add_le_add ?_ le_rfl)
    exact norm_control hC ((h.seq_mem i).sub h.mem) hleft.1 (.of_forall fun x => by
      change ‖a i x • (f i x-v x)‖ ≤ C*‖f i x-v x‖
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hB i x) (norm_nonneg _))
  · change Tendsto (fun i => C*lpNorm (f i-v) (ENNReal.ofReal p) volume +
      lpNorm (fun x => (a i x-b x) • v x) (ENNReal.ofReal p) volume) atTop (𝓝 0)
    simpa only [mul_zero,add_zero] using (h.lim.const_mul C).add rem

end Strong

end BlaschkeLebesgue.MixedBoundaryTests

end

section

open Set Filter Function MeasureTheory Topology

open scoped ENNReal ContDiff

open OMA.S_arxiv_2011_07244

namespace BlaschkeLebesgue.ShapeVariation

private lemma linear_multiplier_memLp {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {q : ℝ≥0∞} {A : Plane → E →L[ℝ] F} (hA : Continuous A)
    {C : ℝ} (hC : ∀ x y, ‖A x y‖ ≤ C*‖y‖) {f : Plane → E} (hf : MemLp f q volume) :
    MemLp (fun x => A x (f x)) q volume := by
  have hc : Continuous (fun z : E × (E →L[ℝ] F) => z.2 z.1) := continuous_snd.clm_apply continuous_fst
  exact hf.of_le_mul (hc.comp_aestronglyMeasurable (hf.1.prodMk hA.aestronglyMeasurable)) (ae_of_all _ fun x => hC x _)

private lemma linear_multiplier_limit {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {q : ℝ≥0∞} {A : Plane → E →L[ℝ] F} (hA : Continuous A)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x y, ‖A x y‖ ≤ C*‖y‖)
    {f : ℕ → Plane → E} {v : Plane → E} (hf : ∀ i, MemLp (f i) q volume) (hv : MemLp v q volume)
    (ht : Tendsto (fun i => lpNorm (f i-v) q volume) atTop (𝓝 0)) :
    Tendsto (fun i => lpNorm ((fun x => A x (f i x)) - fun x => A x (v x)) q volume) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => lpNorm_nonneg) (g := fun i => C*lpNorm (f i-v) q volume)
  · intro i
    have hb : ∀ᵐ x : Plane, ‖A x (f i x) - A x (v x)‖ ≤ C*‖f i x-v x‖ := ae_of_all _ fun x => by
      rw [← map_sub]; exact hC _ _
    have hx := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((hf i).sub hv).eLpNorm_ne_top)
      (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := (fun x => A x (f i x)) - fun x => A x (v x))
        (g := f i-v) hb q)
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC0,toReal_eLpNorm ((hf i).sub hv).1,
      toReal_eLpNorm ((linear_multiplier_memLp hA hC (hf i)).sub (linear_multiplier_memLp hA hC hv)).1] at hx
    exact hx
  · simpa only [mul_zero] using ht.const_mul C

theorem ZeroTraceTrial.mul_smooth_into {K L : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1 ≤ p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    {η : Plane → ℝ} (hη : ContDiff ℝ ∞ η) (hsη : HasCompactSupport η)
    (hsL : tsupport η ∩ interior K ⊆ interior L) :
    ZeroTraceTrial L p (fun x => η x*u x) (fun x => η x • G x + u x • fderiv ℝ η x) := by
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.mpr hp
  obtain ⟨hu,hG,f,hf,hfu,hfG⟩ := hz
  have hc i : HasCompactSupport (f i) := hK.of_isClosed_subset (isClosed_tsupport _) ((hf i).2.trans interior_subset)
  have hm i : MemLp (f i) q volume := (hf i).1.continuous.memLp_of_hasCompactSupport (hc i)
  have hDm i : MemLp (fderiv ℝ (f i)) q volume := ((hf i).1.continuous_fderiv (by simp)
    ).memLp_of_hasCompactSupport ((hc i).fderiv ℝ)
  obtain ⟨B,hB⟩ := hsη.exists_bound_of_continuous hη.continuous
  obtain ⟨D,hD⟩ := (hsη.fderiv ℝ).exists_bound_of_continuous (hη.continuous_fderiv (by simp))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  let A (x : Plane) := η x • ContinuousLinearMap.id ℝ ℝ
  let T (x : Plane) := η x • ContinuousLinearMap.id ℝ (Plane →L[ℝ] ℝ)
  let S (x : Plane) := (ContinuousLinearMap.id ℝ ℝ).smulRight (fderiv ℝ η x)
  have hA : Continuous A := hη.continuous.smul continuous_const
  have hT : Continuous T := hη.continuous.smul continuous_const
  have hS : Continuous S := ((ContinuousLinearMap.smulRightL ℝ ℝ (Plane →L[ℝ] ℝ)) (ContinuousLinearMap.id ℝ ℝ)).continuous.comp (hη.continuous_fderiv (by simp))
  have hAb x y : ‖A x y‖ ≤ B*‖y‖ := by
    simpa [A,norm_smul] using mul_le_mul_of_nonneg_right (hB x) (norm_nonneg y)
  have hTb x y : ‖T x y‖ ≤ B*‖y‖ := by
    simpa [T,norm_smul] using mul_le_mul_of_nonneg_right (hB x) (norm_nonneg y)
  have hSb x (y : ℝ) : ‖S x y‖ ≤ D*‖y‖ := by
    simpa only [S,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,norm_smul,mul_comm D] using
      mul_le_mul_of_nonneg_left (hD x) (norm_nonneg y)
  have hV := linear_multiplier_memLp hA hAb hu
  have hG₁ := linear_multiplier_memLp hT hTb hG
  have hG₂ := linear_multiplier_memLp hS hSb hu
  have hd i x : fderiv ℝ (fun y => η y*f i y) x = T x (fderiv ℝ (f i) x) + S x (f i x) :=
    ((hη.differentiable (by simp) x).hasFDerivAt.mul ((hf i).1.differentiable (by simp) x).hasFDerivAt).fderiv
  refine ⟨hV,hG₁.add hG₂,fun i x => η x*f i x,fun i => ⟨hη.mul (hf i).1,?_⟩,
    linear_multiplier_limit hA hB0 hAb hm hu hfu,?_⟩
  · exact (subset_inter tsupport_mul_subset_left (tsupport_mul_subset_right.trans (hf i).2)).trans hsL
  · have h1 := linear_multiplier_limit hT hB0 hTb hDm hG hfG
    have h2 := linear_multiplier_limit hS hD0 hSb hm hu hfu
    apply squeeze_zero (fun _ => lpNorm_nonneg) _ (by simpa only [add_zero] using h1.add h2)
    intro i
    have eqn : fderiv ℝ (fun y => η y*f i y) - (fun x => η x • G x+u x • fderiv ℝ η x) =
        ((fun x => T x (fderiv ℝ (f i) x)) - fun x => T x (G x)) +
        ((fun x => S x (f i x)) - fun x => S x (u x)) := by
      funext x
      simp only [Pi.add_apply,Pi.sub_apply,hd]
      change _ + _ - (T x (G x) + S x (u x)) = _
      abel
    rw [eqn]
    exact lpNorm_add_le ((linear_multiplier_memLp hT hTb (hDm i)).sub hG₁) hq

theorem ZeroTraceTrial.mul_smooth {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1 ≤ p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    {η : Plane → ℝ} (hη : ContDiff ℝ ∞ η) (hsη : HasCompactSupport η) :
    ZeroTraceTrial K p (fun x => η x*u x) (fun x => η x • G x + u x • fderiv ℝ η x) :=
  hz.mul_smooth_into hK hp hη hsη inter_subset_right

lemma ZeroTraceTrial.of_smooth {K : Set Plane} (hK : IsCompact K) (p : ℝ) {η : Plane → ℝ}
    (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ interior K) :
    ZeroTraceTrial K p η (fderiv ℝ η) := by
  have hc : HasCompactSupport η := hK.of_isClosed_subset (isClosed_tsupport _) (hs.trans interior_subset)
  exact ⟨hη.continuous.memLp_of_hasCompactSupport hc,
    (hη.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hc.fderiv ℝ), fun _ => η,
    fun _ => ⟨hη,hs⟩, by simp, by simp⟩

theorem ZeroTraceTrial.localized_comp {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1 ≤ p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) {C : NNReal} (hB : ∀ t, ‖deriv F t‖ ≤ C)
    {η : Plane → ℝ} (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ interior K) :
    ZeroTraceTrial K p (fun x => η x*F (u x))
      (fun x => (η x*deriv F (u x)) • G x + F (u x) • fderiv ℝ η x) := by
  let F₀ (t : ℝ) := F t-F 0
  have hd (x : ℝ) : deriv F₀ x = deriv F x := ((hF.differentiable (by simp) x).hasDerivAt.sub_const (F 0)).deriv
  have hh := hz.smooth_comp hK hp (F := F₀) (hF.sub contDiff_const) (sub_self _)
    (C := C) (fun t => hd t ▸ hB t)
  have hc : HasCompactSupport η := hK.of_isClosed_subset (isClosed_tsupport _) (hs.trans interior_subset)
  have h := (hh.mul_smooth hK hp hη hc).add_smul hK hp (ZeroTraceTrial.of_smooth hK p hη hs) (F 0)
  convert h using 1
  · funext x
    change η x * F (u x) = η x * (F (u x)-F 0) + F 0 * η x
    ring
  · funext x
    change _ = η x • (deriv F₀ (u x) • G x) + (F (u x)-F 0) • fderiv ℝ η x + F 0 • fderiv ℝ η x
    rw [hd,smul_smul,sub_smul]
    abel

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Filter Function MeasureTheory Topology

open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.Polarization

open BlaschkeLebesgue.ComparisonCells

namespace BlaschkeLebesgue.MixedBoundaryTests

noncomputable def reflectedG (e : Plane ≃ᵃⁱ[ℝ] Plane) (G : Plane → Plane →L[ℝ] ℝ) (x : Plane) : Plane →L[ℝ] ℝ :=
  (G (e x)).comp e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap

theorem strong_reflectedG {e : Plane ≃ᵃⁱ[ℝ] Plane} {p : ℝ} {G : ℕ → Plane → Plane →L[ℝ] ℝ}
    {H : Plane → Plane →L[ℝ] ℝ} (h : Strong p G H) : Strong p (fun i => reflectedG e (G i)) (reflectedG e H) :=
  (h.rigid e).comp ((ContinuousLinearMap.compL ℝ Plane Plane ℝ).flip e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap)

private theorem prod_rule (J : ℝ×ℝ→ℝ) (hJ : Differentiable ℝ J) (a b : Plane→ℝ)
    (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) (x : Plane) :
    fderiv ℝ (fun x => J (a x,b x)) x = (fderiv ℝ J (a x,b x) (1,0)) • fderiv ℝ a x +
      (fderiv ℝ J (a x,b x) (0,1)) • fderiv ℝ b x := by
  let A := fderiv ℝ J (a x,b x)
  have h := ((hJ _).hasFDerivAt.comp x ((ha x).hasFDerivAt.prodMk (hb x).hasFDerivAt)).fderiv
  ext y
  rw [show fderiv ℝ (fun z => J (a z,b z)) x = A.comp ((fderiv ℝ a x).prod (fderiv ℝ b x)) from h]
  change A (fderiv ℝ a x y,fderiv ℝ b x y)=A (1,0)*fderiv ℝ a x y + A (0,1)*fderiv ℝ b x y
  have he (s t : ℝ) : (s,t)=s • (1,0) + t • (0,1) := by ext <;> simp
  rw [he (fderiv ℝ a x y) (fderiv ℝ b x y),map_add,map_smul,map_smul]
  simp only [smul_eq_mul]; ring

namespace Cell

variable {K : Set Plane} (D : Cell K)

noncomputable def testGradient (i : Fin 2) (J : ℝ×ℝ→ℝ) (u : Plane→ℝ) (G : Plane→Plane→L[ℝ]ℝ)
    (x : Plane) : Plane →L[ℝ] ℝ :=
  if D.X i x < D.X (1-i) x then (fderiv ℝ J (u x,u (D.E x)) (1,0)) • G x +
      (fderiv ℝ J (u x,u (D.E x)) (0,1)) • reflectedG D.E G x else 0

theorem halfTest_deriv (i : Fin 2) (J : ℝ×ℝ→ℝ) (hJ : ContDiff ℝ ∞ J)
    {δ : ℝ} (hδ : 0<δ) (hflat : ∀ a b, |b-a|≤δ → J (a,b)=0) {f : Plane→ℝ} (hf : ContDiff ℝ ∞ f) :
    fderiv ℝ (D.halfTest i J f) = D.testGradient i J f (fderiv ℝ f) := by
  funext x
  have hc := (D.smooth_X i).continuous
  have hd := (D.smooth_X (1-i)).continuous
  rcases lt_trichotomy (D.X i x) (D.X (1-i) x) with h | h | h
  · have he : D.halfTest i J f =ᶠ[𝓝 x] fun z => J (f z,f (D.E z)) := by
      filter_upwards [hc.continuousAt.eventually_lt hd.continuousAt h] with y hy using if_pos hy
    rw [he.fderiv_eq,testGradient,if_pos h]
    refine (prod_rule J (hJ.differentiable (by simp)) f (f ∘ D.E)
      (hf.differentiable (by simp)) ((hf.comp D.E.toAffineIsometry.toContinuousAffineMap.contDiff).differentiable (by simp)) x).trans ?_
    have hh : fderiv ℝ (f ∘ D.E) x=reflectedG D.E (fderiv ℝ f) x :=
      ((hf.differentiable (by simp) _).hasFDerivAt.comp x D.E.toAffineIsometry.toContinuousAffineMap.hasFDerivAt).fderiv
    rw [hh]; rfl
  · have hx : D.E x=x := by
      apply coeff_equal_fixed D.independent D.fixed_q
      fin_cases i
      · exact h
      · exact h.symm
    have hf' : Continuous (fun y => |f (D.E y)-f y|) := ((hf.continuous.comp D.E.continuous).sub hf.continuous).abs
    have he : D.halfTest i J f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hf'.continuousAt.eventually_lt_const (show |f (D.E x)-f x|<δ by simpa [hx] using hδ)] with y hy
      unfold halfTest
      split_ifs
      · exact hflat _ _ hy.le
      · rfl
    rw [he.fderiv_eq,testGradient,if_neg (not_lt.mpr h.ge)]
    exact (hasFDerivAt_const (0:ℝ) x).fderiv
  · have he : D.halfTest i J f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hd.continuousAt.eventually_lt hc.continuousAt h] with y hy using if_neg hy.not_gt
    rw [he.fderiv_eq,testGradient,if_neg h.not_gt]
    exact (hasFDerivAt_const (0:ℝ) x).fderiv

theorem halfTest_strong (i : Fin 2) {p : ℝ} (hp : 1≤p) {f : ℕ→Plane→ℝ}
    {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ} (h : Strong p f u) (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hg : Strong p (fun j => fderiv ℝ (f j)) G) {J : ℝ×ℝ→ℝ} (hJ : ContDiff ℝ ∞ J)
    (hcJ : HasCompactSupport J) {δ : ℝ} (hδ : 0<δ) (hflat : ∀ a b, |b-a|≤δ → J (a,b)=0) :
    ∃ σ : ℕ→ℕ, StrictMono σ ∧
      Strong p (fun j => D.halfTest i J (f (σ j))) (D.halfTest i J u) ∧
      Strong p (fun j => fderiv ℝ (D.halfTest i J (f (σ j)))) (D.testGradient i J u G) := by
  let z (j : ℕ) (x : Plane) := (f j x,f j (D.E x))
  let w (x : Plane) := (u x,u (D.E x))
  have H : Strong p z w := h.pair (h.rigid D.E) hp
  obtain ⟨σ,hσ,hz⟩ := BlaschkeLebesgue.SymmetricMinimizers.exists_ae_subseq (zero_lt_one.trans_le hp) H.seq_mem H.mem H.lim
  let S := {x | D.X i x < D.X (1-i) x}
  have hS : MeasurableSet S := measurableSet_lt (D.smooth_X i).continuous.measurable (D.smooth_X (1-i)).continuous.measurable
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcJ hJ (by simp)
  have h0 : J 0=0 := hflat 0 0 (by simpa using hδ.le)
  have ht := (((H.subseq hσ).lipschitz hL h0).indicator hS)
  refine ⟨σ,hσ,ht,?_⟩
  have hW {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {P : ℕ→Plane→V} {Q : Plane→V} (hP : Strong p P Q) (a : ℝ×ℝ) :
      Strong p (fun j x => fderiv ℝ J (z (σ j) x) a • P (σ j) x)
        (fun x => fderiv ℝ J (w x) a • Q x) := by
    let A (z : ℝ×ℝ) := fderiv ℝ J z a
    have hA : Continuous A := (hJ.continuous_fderiv (by simp)).clm_apply continuous_const
    obtain ⟨C,hC⟩ := (hcJ.fderiv_apply ℝ a).exists_bound_of_continuous hA
    exact (hP.subseq hσ).weight hp (fun j => hA.comp_aestronglyMeasurable (H.seq_mem _).1)
      (hA.comp_aestronglyMeasurable H.mem.1) ((norm_nonneg _).trans (hC 0))
      (fun j x => hC _) (fun x => hC _) (hz.mono fun x hx => (hA.tendsto _).comp hx)
  have h1 := hW hg (1,0)
  have h2 := hW (strong_reflectedG (e := D.E) hg) (0,1)
  simp only [D.halfTest_deriv i J hJ hδ hflat (hf _)]
  exact (h1.add h2 hp).indicator hS

end Cell

end BlaschkeLebesgue.MixedBoundaryTests

end

section

open Set Metric Filter MeasureTheory OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.Caps BlaschkeLebesgue.H2Endpoints BlaschkeLebesgue.CircularHexagons

open BlaschkeLebesgue.CircularSectors BlaschkeLebesgue.CircleRadii

open scoped Topology ContDiff

namespace BlaschkeLebesgue.RadialDeformation

structure GaugeBody (K : Set Plane) : Prop where
  convex : Convex ℝ K
  closed : IsClosed K
  zero_nhds : K ∈ 𝓝 0
  outer : K ⊆ closedBall 0 1

theorem hexagon_gaugeBody {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) : GaugeBody (circularHexagon r u) := by
  have hr := minRadius_pos.trans_le hlo
  refine ⟨convex_hexagon hlo hhi hu,?_,?_,?_⟩
  · rw [hexagon_eq_disks hlo hhi hu]; exact isClosed_iInter fun _ => isClosed_closedBall
  · rw [← mem_interior_iff_mem_nhds,hexagon_interior_eq_balls hlo hhi hu]; exact mem_iInter.mpr fun s => (side_sector hlo hhi hu s).1
  · exact (hexagon_subset_radialCaps hr.le hu.1).trans ((radialCaps_subset_outer hr.le hhi hu.1).trans (closedBall_subset_closedBall (by linarith)))

theorem GaugeBody.norm_le_gauge {K : Set Plane} (hK : GaugeBody K) (x : Plane) : ‖x‖ ≤ gauge K x := by
  simpa using gauge_mono (absorbent_nhds_zero hK.zero_nhds) hK.outer x

theorem GaugeBody.gauge_pos {K : Set Plane} (hK : GaugeBody K) {x : Plane} (hx : x ≠ 0) : 0 < gauge K x :=
  (norm_pos_iff.mpr hx).trans_le (hK.norm_le_gauge x)

noncomputable def radialMap (K L : Set Plane) (x : Plane) : Plane := (gauge K x/gauge L x) • x

theorem radialMap_smul (K L : Set Plane) (x : Plane) {t : ℝ} (ht : 0 ≤ t) : radialMap K L (t • x) = t • radialMap K L x := by
  rcases ht.eq_or_lt with h | h
  · simp [← h,radialMap]
  unfold radialMap
  simp only [gauge_smul_of_nonneg h.le,smul_eq_mul,smul_smul]
  rw [mul_div_mul_left _ _ h.ne',mul_comm]

theorem gauge_radialMap {K L : Set Plane} (hL : GaugeBody L) (x : Plane) : gauge L (radialMap K L x) = gauge K x := by
  by_cases hx : x = 0
  · simp [hx,radialMap,gauge_zero]
  rw [radialMap,gauge_smul_of_nonneg (div_nonneg (gauge_nonneg x) (gauge_nonneg x)),smul_eq_mul,div_mul_cancel₀ _ (hL.gauge_pos hx).ne']

theorem radialMap_inverse {K L : Set Plane} (hK : GaugeBody K) (hL : GaugeBody L) (x : Plane) : radialMap L K (radialMap K L x) = x := by
  by_cases hx : x = 0
  · simp [hx,radialMap]
  let t := gauge K x/gauge L x
  have ht : 0 ≤ t := div_nonneg (gauge_nonneg _) (gauge_nonneg _)
  rw [show radialMap K L x = t • x from rfl,radialMap_smul _ _ _ ht,radialMap,smul_smul]
  have h1 : t*(gauge L x/gauge K x) = 1 := by dsimp [t]; field_simp [(hK.gauge_pos hx).ne',(hL.gauge_pos hx).ne']
  rw [h1,one_smul]

theorem radialMap_lipschitz {K L : Set Plane} (hK : GaugeBody K) (hL : GaugeBody L) :
    ∃ C, LipschitzWith C (radialMap K L) := by
  obtain ⟨A,hA⟩ := hK.convex.lipschitz_gauge hK.zero_nhds
  obtain ⟨B,hB⟩ := hL.convex.lipschitz_gauge hL.zero_nhds
  let f := fun x => gauge K x/gauge L x
  have hfm (x : Plane) : f x*gauge L x = gauge K x := by
    by_cases h : x=0
    · simp [h,gauge_zero,f]
    · exact div_mul_cancel₀ _ (hL.gauge_pos h).ne'
  have hf0 (x : Plane) : 0 ≤ f x := div_nonneg (gauge_nonneg _) (gauge_nonneg _)
  have hfu (x : Plane) : f x ≤ A := by
    by_cases h : x=0
    · simp [h,gauge_zero,f]
    have ha := hA.dist_le_mul x 0
    rw [gauge_zero,Real.dist_eq,sub_zero,abs_of_nonneg (gauge_nonneg _),dist_zero_right] at ha
    apply (div_le_iff₀ (hL.gauge_pos h)).mpr
    exact ha.trans (mul_le_mul_of_nonneg_left (hL.norm_le_gauge x) A.coe_nonneg)
  refine ⟨A+(A+A*B),LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have ha := hA.dist_le_mul x y
  have hb := hB.dist_le_mul y x
  rw [Real.dist_eq] at ha hb
  rw [dist_comm y x] at hb
  have he : (f x-f y)*gauge L y = (gauge K x-gauge K y)+f x*(gauge L y-gauge L x) := by
    linear_combination (norm := ring) (hfm x) - (hfm y)
  have hv : |f x-f y| * ‖y‖ ≤ (A+A*B : ℝ)*dist x y := by
    calc
      _ ≤ |f x-f y| * gauge L y := mul_le_mul_of_nonneg_left (hL.norm_le_gauge _) (abs_nonneg _)
      _ = |(f x-f y)*gauge L y| := by rw [abs_mul,abs_of_nonneg (gauge_nonneg _)]
      _ ≤ |gauge K x-gauge K y| + |f x| * |gauge L y-gauge L x| := by rw [he,← abs_mul]; exact abs_add_le ..
      _ ≤ A*dist x y + A*(B*dist x y) := add_le_add ha (mul_le_mul (by simpa [abs_of_nonneg (hf0 _)] using hfu x) hb (abs_nonneg _) A.coe_nonneg)
      _ = _ := by ring
  have hx : radialMap K L x - radialMap K L y = (f x) • (x-y) + (f x - f y) • y := by change f x • x - f y • y = _; module
  rw [dist_eq_norm,hx]
  have hh := norm_add_le ((f x) • (x-y)) ((f x-f y) • y)
  rw [norm_smul_of_nonneg (hf0 _),norm_smul,Real.norm_eq_abs,← dist_eq_norm] at hh
  push_cast
  nlinarith only [hh,hv,mul_le_mul_of_nonneg_right (hfu x) (dist_nonneg (x:=x) (y:=y))]

noncomputable def radialHomeomorph {K L : Set Plane} (hK : GaugeBody K) (hL : GaugeBody L) : Plane ≃ₜ Plane where
  toFun := radialMap K L
  invFun := radialMap L K
  left_inv := radialMap_inverse hK hL
  right_inv := radialMap_inverse hL hK
  continuous_toFun := (radialMap_lipschitz hK hL).choose_spec.continuous
  continuous_invFun := (radialMap_lipschitz hL hK).choose_spec.continuous

theorem radialHomeomorph_image {K L : Set Plane} (hK : GaugeBody K) (hL : GaugeBody L) : radialHomeomorph hK hL '' K = L := by
  let e := radialHomeomorph hK hL
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  change (e x ∈ e '' K) ↔ e x ∈ L
  simp only [mem_image,e.injective.eq_iff,exists_eq_right]
  rw [← hK.closed.closure_eq,← hL.closed.closure_eq,← gauge_le_one_iff_mem_closure hK.convex hK.zero_nhds,
    ← gauge_le_one_iff_mem_closure hL.convex hL.zero_nhds]
  rw [show e x=radialMap K L x from rfl,gauge_radialMap hL]

noncomputable def direction (x : Plane) : Plane := ‖x‖⁻¹ • x

theorem direction_norm {x : Plane} (hx : x ≠ 0) : ‖direction x‖=1 := by
  simp [direction,norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),norm_ne_zero_iff.mpr hx]

theorem direction_smul {t : ℝ} (ht : 0 < t) (x : Plane) : direction (t • x) = direction x := by
  unfold direction
  rw [norm_smul_of_nonneg ht.le,smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ ht.ne',mul_one]

theorem norm_smul_direction (x : Plane) : ‖x‖ • direction x = x := by
  by_cases hx : x=0
  · simp [hx,direction]
  · simp [direction,smul_smul,norm_ne_zero_iff.mpr hx]

theorem sideCone_smul {u : Fin 3 → Plane} {s : Side} {x : Plane} (hx : x ∈ sideCone u s) {t : ℝ} (ht : 0 ≤ t) : t • x ∈ sideCone u s := by
  obtain ⟨a,b,ha,hb,h⟩ := hx
  exact ⟨t*a,t*b,mul_nonneg ht ha,mul_nonneg ht hb,by rw [h,smul_add,smul_smul,smul_smul]⟩

theorem gauge_eq_radial {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2) {u : Fin 3 → Plane} (hu : IsEquilateralFrame u)
    {s : Side} {x : Plane} (hx : x ∈ sideCone u s) (hx0 : x ≠ 0) :
    gauge (circularHexagon r u) x = ‖x‖ / circleRadius (sideCenter r u s) (direction x) := by
  let K := circularHexagon r u
  let n := direction x
  let ρ := circleRadius (sideCenter r u s) n
  have hK := hexagon_gaugeBody hlo hhi hu
  have hn : n ∈ sideCone u s := sideCone_smul hx (inv_nonneg.mpr (norm_nonneg x))
  have hR : 0 < ρ := circleRadius_pos (by simpa [mem_ball] using (side_sector hlo hhi hu s).1) n
  have hb : ρ • n ∈ frontier K := by
    rw [show K=circularHexagon r u from rfl,frontier_hexagon hlo hhi hu]
    exact mem_iUnion.mpr ⟨s,(hexagon_ray hlo hhi hu s (direction_norm hx0) hn).1⟩
  have hg := (gauge_eq_one_iff_mem_frontier hK.convex hK.zero_nhds).mpr hb
  rw [gauge_smul_of_nonneg hR.le,smul_eq_mul] at hg
  calc
    gauge K x = gauge K (‖x‖ • n) := congrArg _ (norm_smul_direction x).symm
    _ = ‖x‖ * gauge K n := by rw [gauge_smul_of_nonneg (norm_nonneg _),smul_eq_mul]
    _ = ‖x‖ / ρ := by apply (eq_div_iff hR.ne').mpr; linear_combination (norm := ring) ‖x‖*hg

noncomputable def branch (r t : ℝ) (u : Fin 3 → Plane) (s : Side) (x : Plane) : Plane :=
  (circleRadius (sideCenter t u s) (direction x) / circleRadius (sideCenter r u s) (direction x)) • x

theorem radialMap_eq_branch {r t : ℝ} (hr : r ∈ Icc (1-1/Real.sqrt 3) (1/2)) (ht : t ∈ Icc (1-1/Real.sqrt 3) (1/2))
    {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) {s : Side} {x : Plane} (hx : x ∈ sideCone u s) :
    radialMap (circularHexagon r u) (circularHexagon t u) x = branch r t u s x := by
  by_cases hx0 : x=0
  · simp [hx0,radialMap,branch]
  rw [radialMap,branch,gauge_eq_radial hr.1 hr.2 hu hx hx0,gauge_eq_radial ht.1 ht.2 hu hx hx0]
  congr 1
  have hR (r : ℝ) (h : r ∈ Icc (1-1/Real.sqrt 3) (1/2)) : circleRadius (sideCenter r u s) (direction x) ≠ 0 :=
    (circleRadius_pos (by simpa [mem_ball] using (side_sector h.1 h.2 hu s).1) _).ne'
  field_simp [norm_ne_zero_iff.mpr hx0,hR r hr,hR t ht]

def regular (u : Fin 3 → Plane) : Set Plane := (⋃ s : Side, interior (sideCone u s)) \ {0}

theorem regular_open (u : Fin 3 → Plane) : IsOpen (regular u) := (isOpen_iUnion fun _ => isOpen_interior).sdiff isClosed_singleton

private theorem convex_sideCone (u : Fin 3 → Plane) (s : Side) : Convex ℝ (sideCone u s) := by
  rintro x ⟨a,b,ha,hb,hx⟩ y ⟨c,d,hc,hd,hy⟩ v w hv hw _
  exact ⟨v*a+w*c,v*b+w*d,by positivity,by positivity,by rw [hx,hy]; module⟩

theorem regular_ae {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) : ∀ᵐ x ∂volume, x ∈ regular u := by
  have hside (s : Side) : ∀ᵐ x : Plane ∂volume, x ∈ sideCone u s → x ∈ interior (sideCone u s) := by
    have he := interior_ae_eq_of_null_frontier ((convex_sideCone u s).addHaar_frontier volume)
    filter_upwards [he] with x hx
    exact (Iff.of_eq hx).mpr
  filter_upwards [ae_all_iff.mpr hside,volume.ae_ne (0:Plane)] with x hx hx0
  obtain ⟨i,j,l,n,hij,hl,hn,h⟩ := frame_wedge_cover hu x
  let s : Side := ⟨(i,j),hij⟩
  have hc : x ∈ sideCone u s := ⟨l,n,hl,hn,by simpa [sideCone,s,sub_eq_add_neg] using h⟩
  exact ⟨mem_iUnion.mpr ⟨s,hx s hc⟩,hx0⟩

private theorem regular_smul {u : Fin 3 → Plane} {x : Plane} (hx : x ∈ regular u) {t : ℝ} (ht : 0 < t) : t • x ∈ regular u := by
  obtain ⟨hx,hx0⟩ := hx
  obtain ⟨s,hs⟩ := mem_iUnion.mp hx
  apply And.intro (mem_iUnion.mpr ⟨s,?_⟩) (show t • x ≠ 0 from smul_ne_zero ht.ne' hx0)
  have hsub : (fun y : Plane => t • y) '' interior (sideCone u s) ⊆ sideCone u s :=
    fun _ ⟨y,hy,he⟩ => he ▸ sideCone_smul (interior_subset hy) ht.le
  exact interior_maximal hsub ((isOpenMap_smul₀ ht.ne') _ isOpen_interior) (mem_image_of_mem _ hs)

theorem regular_image {u : Fin 3 → Plane} {K L : Set Plane} (hK : GaugeBody K) (hL : GaugeBody L) :
    radialHomeomorph hK hL '' regular u = regular u := by
  have hm {K L : Set Plane} (hK : GaugeBody K) (hL : GaugeBody L) {x : Plane} (hx : x ∈ regular u) : radialMap K L x ∈ regular u :=
    regular_smul hx (div_pos (hK.gauge_pos hx.2) (hL.gauge_pos hx.2))
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩; exact hm hK hL hy
  · intro hx; exact ⟨radialMap L K x,hm hL hK hx,radialMap_inverse hL hK x⟩

theorem direction_smooth {x : Plane} (hx : x ≠ 0) : ContDiffAt ℝ ∞ direction x :=
  ((contDiffAt_id.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id

theorem branch_smooth {r t : ℝ} (hr : r ∈ Icc (1-1/Real.sqrt 3) (1/2)) (ht : t ∈ Icc (1-1/Real.sqrt 3) (1/2))
    {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) (s : Side) {x : Plane} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (branch r t u s) x := by
  have h0 (v : ℝ) (hv : v ∈ Icc (1-1/Real.sqrt 3) (1/2)) : ‖sideCenter v u s‖ < 1 := by simpa [mem_ball] using (side_sector hv.1 hv.2 hu s).1
  have hR (v : ℝ) (hv : v ∈ Icc (1-1/Real.sqrt 3) (1/2)) : ContDiffAt ℝ ∞ (fun z => circleRadius (sideCenter v u s) (direction z)) x := by
    change ContDiffAt ℝ ∞ ((fun p : Plane × Plane => circleRadius p.1 p.2) ∘ fun z => (sideCenter v u s,direction z)) x
    apply ContDiffAt.comp x _ (contDiffAt_const.prodMk (direction_smooth hx))
    exact smooth_circleRadius (h0 v hv)
  exact ((hR t ht).div (hR r hr) (circleRadius_pos (h0 r hr) _).ne').smul contDiffAt_id

theorem radialMap_smoothOn {r t : ℝ} (hr : r ∈ Icc (1-1/Real.sqrt 3) (1/2)) (ht : t ∈ Icc (1-1/Real.sqrt 3) (1/2))
    {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) : ContDiffOn ℝ 1 (radialMap (circularHexagon r u) (circularHexagon t u)) (regular u) := by
  intro x hx
  obtain ⟨s,hs⟩ := mem_iUnion.mp hx.1
  have he : radialMap (circularHexagon r u) (circularHexagon t u) =ᶠ[𝓝 x] branch r t u s :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hs) fun y hy => radialMap_eq_branch hr ht hu (interior_subset hy)
  exact ((branch_smooth hr ht hu s hx.2).of_le (by simp)).congr_of_eventuallyEq he |>.contDiffWithinAt

noncomputable def hexagonDeformation {r t : ℝ} (hr : r ∈ Icc (1-1/Real.sqrt 3) (1/2)) (ht : t ∈ Icc (1-1/Real.sqrt 3) (1/2))
    {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) : BlaschkeLebesgue.ShapeVariation.Deformation where
  map := radialHomeomorph (hexagon_gaugeBody hr.1 hr.2 hu) (hexagon_gaugeBody ht.1 ht.2 hu)
  inverseLip := radialMap_lipschitz (hexagon_gaugeBody ht.1 ht.2 hu) (hexagon_gaugeBody hr.1 hr.2 hu)
  regular := regular u
  isOpen_regular := regular_open u
  regular_ae := regular_ae hu
  image_regular_ae := by rw [regular_image]; exact regular_ae hu
  smoothOn := radialMap_smoothOn hr ht hu
  inverseSmoothOn := by rw [regular_image]; exact radialMap_smoothOn ht hr hu

theorem hexagonDeformation_image {r t : ℝ} (hr : r ∈ Icc (1-1/Real.sqrt 3) (1/2)) (ht : t ∈ Icc (1-1/Real.sqrt 3) (1/2))
    {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) : (hexagonDeformation hr ht hu).map '' circularHexagon r u = circularHexagon t u :=
  radialHomeomorph_image (hexagon_gaugeBody hr.1 hr.2 hu) (hexagon_gaugeBody ht.1 ht.2 hu)

end BlaschkeLebesgue.RadialDeformation

end

section

open Set Metric Filter MeasureTheory OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.Caps BlaschkeLebesgue.CircularHexagons BlaschkeLebesgue.CircularSectors

open BlaschkeLebesgue.CircleRadii BlaschkeLebesgue.RadialDeformation BlaschkeLebesgue.ShapeVariation

open scoped ContDiff Topology

namespace BlaschkeLebesgue.HexagonCoefficients

set_option maxHeartbeats 1000000 in
noncomputable abbrev rLo : ℝ := 1-1/Real.sqrt 3

set_option maxHeartbeats 1000000 in
noncomputable abbrev rHi : ℝ := 1/2

set_option maxHeartbeats 1000000 in
def Window (r d : ℝ) : Prop := ∀ t ∈ Icc (-1:ℝ) 1, r+d*t ∈ Ioo rLo rHi

set_option maxHeartbeats 1000000 in
theorem exists_window {r : ℝ} (hr : r ∈ Ioo rLo rHi) : ∃ d : ℝ, 0 < d ∧ Window r d := by
  let d := min (r-rLo) (rHi-r)/2
  have hd : 0 < d := div_pos (lt_min (sub_pos.mpr hr.1) (sub_pos.mpr hr.2)) (by norm_num)
  have ha : 2*d ≤ r-rLo := by dsimp [d]; linarith [min_le_left (r-rLo) (rHi-r)]
  have hb : 2*d ≤ rHi-r := by change 2*(min (r-rLo) (rHi-r)/2) ≤ rHi-r; rw [show 2*(min (r-rLo) (rHi-r)/2) = min (r-rLo) (rHi-r) by ring]; exact min_le_right ..
  refine ⟨d,hd,fun t ht => ⟨?_,?_⟩⟩
  · nlinarith [mul_le_mul_of_nonneg_left ht.1 hd.le]
  · nlinarith [mul_le_mul_of_nonneg_left ht.2 hd.le]

set_option maxHeartbeats 1000000 in
noncomputable def clipped (r d t : ℝ) := max rLo (min rHi (r+d*t))

set_option maxHeartbeats 1000000 in
private theorem clip_mem {r d : ℝ} (hr : r ∈ Ioo rLo rHi) (t : ℝ) : clipped r d t ∈ Icc rLo rHi :=
  ⟨le_max_left ..,max_le (hr.1.trans hr.2).le (min_le_left ..)⟩

set_option maxHeartbeats 1000000 in
theorem clip_eq {r d t : ℝ} (ht : r+d*t ∈ Icc rLo rHi) : clipped r d t = r+d*t := by
  unfold clipped; rw [min_eq_right ht.2,max_eq_right ht.1]

set_option maxHeartbeats 1000000 in
noncomputable def deformation {r : ℝ} (hr : r ∈ Ioo rLo rHi) (d t : ℝ) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) : Deformation := hexagonDeformation ⟨hr.1.le,hr.2.le⟩ (clip_mem (d:=d) hr t) hu

set_option maxHeartbeats 1000000 in
theorem deformation_zero {r : ℝ} (hr : r ∈ Ioo rLo rHi) (d : ℝ) {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) :
    (deformation hr d 0 hu).map = Homeomorph.refl Plane := by
  have heq : clipped r d 0=r := by simpa using clip_eq (r:=r) (d:=d) (t:=0) (by simpa using show r ∈ Icc rLo rHi from ⟨hr.1.le,hr.2.le⟩)
  apply Homeomorph.ext
  intro x
  change radialMap (circularHexagon r u) (circularHexagon (clipped r d 0) u) x = x
  by_cases hx : x=0
  · simp [hx,radialMap]
  · simp [heq,radialMap,((hexagon_gaugeBody hr.1.le hr.2.le hu).gauge_pos hx).ne']

set_option maxHeartbeats 1000000 in
theorem deformation_image {r : ℝ} (hr : r ∈ Ioo rLo rHi) {d t : ℝ} (hw : Window r d) (ht : t ∈ Icc (-1:ℝ) 1)
    {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) : (deformation hr d t hu).map '' circularHexagon r u = circularHexagon (r+d*t) u := by
  rw [show (deformation hr d t hu).map '' circularHexagon r u = circularHexagon (clipped r d t) u from
    hexagonDeformation_image ⟨hr.1.le,hr.2.le⟩ (clip_mem (d:=d) hr t) hu,clip_eq ⟨(hw t ht).1.le,(hw t ht).2.le⟩]

set_option maxHeartbeats 1000000 in
private theorem center_smooth {r : ℝ} (hr : r ∈ Ioo rLo rHi) (u : Fin 3 → Plane) (s : Side) : ContDiffAt ℝ ∞ (fun t => sideCenter t u s) r := by
  have hR : 0 < r := BlaschkeLebesgue.Caps.minRadius_pos.trans hr.1
  have h1 : r < 1 := by have := hr.2; dsimp [rHi] at this; linarith
  have hD : 0 < 3*chordSq (1-r) r := by unfold chordSq; nlinarith only [sq_nonneg (r-1/2)]
  have hP : 0 < 1-chordSq (1-r) r/4 := by unfold chordSq; nlinarith only [mul_pos hR (sub_pos.mpr h1)]
  have ho : ContDiffAt ℝ ∞ (fun t => arcOffset (1-t) t) r := by
    have h : ContDiffAt ℝ ∞ (fun ρ => (1-chordSq (1-ρ) ρ/4)/(3*chordSq (1-ρ) ρ)) r := by
      unfold chordSq at hD ⊢; fun_prop (disch := first | exact hD.ne' | norm_num)
    exact h.sqrt (div_pos hP hD).ne'
  unfold sideCenter arcCenter point
  fun_prop

set_option maxHeartbeats 1000000 in
theorem branch_param_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : V → ℝ} {x : V → Plane} {v : V} (ha : ContDiffAt ℝ ∞ a v) (hb : ContDiffAt ℝ ∞ b v) (hx : ContDiffAt ℝ ∞ x v)
    (hA : a v ∈ Ioo rLo rHi) (hB : b v ∈ Ioo rLo rHi) (h0 : x v ≠ 0) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) (s : Side) : ContDiffAt ℝ ∞ (fun z => branch (a z) (b z) u s (x z)) v := by
  have hd := (direction_smooth h0).comp v hx
  have hRad (q : V → ℝ) (hq : ContDiffAt ℝ ∞ q v) (hQ : q v ∈ Ioo rLo rHi) :
      ContDiffAt ℝ ∞ (fun z => circleRadius (sideCenter (q z) u s) (direction (x z))) v := by
    have hC := (center_smooth hQ u s).comp v hq
    have hn : ‖sideCenter (q v) u s‖<1 := by simpa [mem_ball] using (side_sector hQ.1.le hQ.2.le hu s).1
    change ContDiffAt ℝ ∞ ((fun z : Plane × Plane => circleRadius z.1 z.2) ∘ fun z => (sideCenter (q z) u s, direction (x z))) v
    apply ContDiffAt.comp v _ (hC.prodMk hd)
    exact smooth_circleRadius hn
  have hn : ‖sideCenter (a v) u s‖<1 := by simpa [mem_ball] using (side_sector hA.1.le hA.2.le hu s).1
  exact ((hRad b hb hB).div (hRad a ha hA) (circleRadius_pos hn _).ne').smul hx

set_option maxHeartbeats 1000000 in
private theorem branch_smul (r t : ℝ) (u : Fin 3 → Plane) (s : Side) {h : ℝ} (hh : 0 < h) (x : Plane) :
    branch r t u s (h • x) = h • branch r t u s x := by
  simp only [branch,direction_smul hh,smul_smul]; rw [mul_comm]

set_option maxHeartbeats 1000000 in
private theorem branch_nonzero {r t : ℝ} (hr : r ∈ Ioo rLo rHi) (ht : t ∈ Ioo rLo rHi)
    {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) (s : Side) {x : Plane} (hx : x ≠ 0) : branch r t u s x ≠ 0 := by
  have hpos (r : ℝ) (h : r ∈ Ioo rLo rHi) : 0 < circleRadius (sideCenter r u s) (direction x) :=
    circleRadius_pos (by simpa [mem_ball] using (side_sector h.1.le h.2.le hu s).1) _
  exact smul_ne_zero (div_pos (hpos t ht) (hpos r hr)).ne' hx

set_option maxHeartbeats 1000000 in
private theorem branch_inverse {r t : ℝ} (hr : r ∈ Ioo rLo rHi) (ht : t ∈ Ioo rLo rHi)
    {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) (s : Side) (x : Plane) : branch t r u s (branch r t u s x) = x := by
  have hpos (r : ℝ) (h : r ∈ Ioo rLo rHi) : 0 < circleRadius (sideCenter r u s) (direction x) :=
    circleRadius_pos (by simpa [mem_ball] using (side_sector h.1.le h.2.le hu s).1) _
  rw [branch,branch,direction_smul (div_pos (hpos t ht) (hpos r hr)),smul_smul]
  rw [show circleRadius (sideCenter r u s) (direction x) / circleRadius (sideCenter t u s) (direction x) *
      (circleRadius (sideCenter t u s) (direction x) / circleRadius (sideCenter r u s) (direction x)) = 1 by field_simp [(hpos r hr).ne',(hpos t ht).ne'],one_smul]

set_option maxHeartbeats 1000000 in
noncomputable def forwardD (r d : ℝ) (u : Fin 3 → Plane) (s : Side) (z : ℝ × Plane) : Plane →L[ℝ] Plane :=
  fderiv ℝ (branch r (r+d*z.1) u s) z.2

set_option maxHeartbeats 1000000 in
noncomputable def backwardD (r d : ℝ) (u : Fin 3 → Plane) (s : Side) (z : ℝ × Plane) : Plane →L[ℝ] Plane :=
  fderiv ℝ (branch (r+d*z.1) r u s) (branch r (r+d*z.1) u s z.2)

set_option maxHeartbeats 1000000 in
theorem forwardD_smooth {r d : ℝ} {z : ℝ × Plane} (hr : r ∈ Ioo rLo rHi) (ht : r+d*z.1 ∈ Ioo rLo rHi) (hx : z.2 ≠ 0)
    {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) (s : Side) : ContDiffAt ℝ ∞ (forwardD r d u s) z := by
  apply ContDiffAt.fderiv (n:=∞) (m:=∞) (f := fun p : ℝ × Plane => branch r (r+d*p.1) u s) (g:=Prod.snd) _ contDiffAt_snd (by simp)
  change ContDiffAt ℝ ∞ (fun p : (ℝ × Plane) × Plane => branch r (r+d*p.1.1) u s p.2) (z,z.2)
  exact branch_param_smooth (V:=(ℝ × Plane) × Plane) (a := fun _ => r) (b:=fun w => r+d*w.1.1) (x:=fun w => w.2) (v:=(z,z.2))
    contDiffAt_const (by fun_prop) contDiffAt_snd hr ht hx hu s

set_option maxHeartbeats 1000000 in
theorem backwardD_smooth {r d : ℝ} {z : ℝ × Plane} (hr : r ∈ Ioo rLo rHi) (ht : r+d*z.1 ∈ Ioo rLo rHi) (hx : z.2 ≠ 0)
    {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) (s : Side) : ContDiffAt ℝ ∞ (backwardD r d u s) z := by
  have hF : ContDiffAt ℝ ∞ (fun p : ℝ × Plane => branch r (r+d*p.1) u s p.2) z :=
    branch_param_smooth contDiffAt_const (by fun_prop) contDiffAt_snd hr ht hx hu s
  apply ContDiffAt.fderiv (n:=∞) (m:=∞) (f := fun p : ℝ × Plane => branch (r+d*p.1) r u s) _ hF (by simp)
  exact branch_param_smooth (a := fun w => r+d*w.1.1) (b:=fun _ => r) (x:=fun w => w.2) (v:=(z,branch r (r+d*z.1) u s z.2))
    (by fun_prop) contDiffAt_const contDiffAt_snd ht hr (branch_nonzero hr ht hu s hx) hu s

set_option maxHeartbeats 1000000 in
theorem smooth_det : ContDiff ℝ ∞ (fun A : Plane →L[ℝ] Plane => A.det) := by
  let b := PiLp.basisFun 2 ℝ (Fin 2)
  let m : (Plane →L[ℝ] Plane) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ := ((LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
  have hm (i j : Fin 2) : ContDiff ℝ ∞ (fun A : Plane →L[ℝ] Plane => m A i j) := by
    let L : (Plane →L[ℝ] Plane) →ₗ[ℝ] ℝ := {toFun := fun A => m A i j, map_add' := fun A B => by rw [map_add]; rfl, map_smul' := fun c A => by rw [map_smul]; rfl}
    exact L.toContinuousLinearMap.contDiff
  have h (A : Plane →L[ℝ] Plane) : A.det=m A 0 0*m A 1 1-m A 0 1*m A 1 0 := by
    change LinearMap.det A.toLinearMap= _
    rw [← LinearMap.det_toMatrix b A.toLinearMap,Matrix.det_fin_two]; rfl
  simpa only [h] using ((hm 0 0).mul (hm 1 1)).sub ((hm 0 1).mul (hm 1 0))

set_option maxHeartbeats 1000000 in
private theorem det_ne_zero {r d : ℝ} {z : ℝ × Plane} (hr : r ∈ Ioo rLo rHi) (ht : r+d*z.1 ∈ Ioo rLo rHi) (hx : z.2 ≠ 0)
    {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) (s : Side) : (forwardD r d u s z).det ≠ 0 := by
  let F := branch r (r+d*z.1) u s
  let B := branch (r+d*z.1) r u s
  have hF : DifferentiableAt ℝ F z.2 := (branch_smooth ⟨hr.1.le,hr.2.le⟩ ⟨ht.1.le,ht.2.le⟩ hu s hx).differentiableAt (by simp)
  have hB : DifferentiableAt ℝ B (F z.2) := (branch_smooth ⟨ht.1.le,ht.2.le⟩ ⟨hr.1.le,hr.2.le⟩ hu s (branch_nonzero hr ht hu s hx)).differentiableAt (by simp)
  have heq : B ∘ F = id := funext (branch_inverse hr ht hu s)
  have hd := fderiv_comp z.2 hB hF
  rw [heq,fderiv_id] at hd
  have hprod : (backwardD r d u s z).det*(forwardD r d u s z).det=1 := by
    change LinearMap.det _ * LinearMap.det _ = _
    rw [← LinearMap.det_comp]
    change ((fderiv ℝ B (F z.2)).comp (fderiv ℝ F z.2)).det=1
    rw [← hd]; simp [ContinuousLinearMap.det]
  exact fun h => by rw [h,mul_zero] at hprod; norm_num at hprod

set_option maxHeartbeats 1000000 in
noncomputable def jacBranch (r d : ℝ) (u : Fin 3 → Plane) (s : Side) (z : ℝ × Plane) : ℝ := |(forwardD r d u s z).det|

set_option maxHeartbeats 1000000 in
private theorem jacBranch_smooth {r d : ℝ} {z : ℝ × Plane} (hr : r ∈ Ioo rLo rHi) (ht : r+d*z.1 ∈ Ioo rLo rHi) (hx : z.2 ≠ 0)
    {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) (s : Side) : ContDiffAt ℝ ∞ (jacBranch r d u s) z :=
  ((smooth_det.contDiffAt).comp z (forwardD_smooth hr ht hx hu s)).abs (det_ne_zero hr ht hx hu s)

set_option maxHeartbeats 1000000 in
private theorem fderiv_homogeneous (F : Plane → Plane) (hh : ∀ t : ℝ, 0 < t → ∀ x, F (t • x) = t • F x) (x : Plane) {t : ℝ} (ht : 0<t) :
    fderiv ℝ F (t • x) = fderiv ℝ F x := by
  have he : (fun y => F (t • y)) = t • F := funext (hh t ht)
  have hd := congrArg (fun g : Plane → Plane => fderiv ℝ g x) he
  change fderiv ℝ (fun y => F (t • y)) x = fderiv ℝ (t • F) x at hd
  rw [fderiv_comp_smul,fderiv_const_smul_field] at hd
  exact smul_right_injective _ ht.ne' hd

set_option maxHeartbeats 1000000 in
private theorem jacBranch_homogeneous (r d : ℝ) (u : Fin 3 → Plane) (s : Side) (t : ℝ) {v : ℝ} (hv : 0 < v) (x : Plane) :
    jacBranch r d u s (t,v • x) = jacBranch r d u s (t,x) := by
  unfold jacBranch forwardD
  rw [fderiv_homogeneous _ (fun t ht x => branch_smul _ _ _ _ ht x) _ hv]

set_option maxHeartbeats 1000000 in
private theorem backwardD_homogeneous (r d : ℝ) (u : Fin 3 → Plane) (s : Side) (t : ℝ) {v : ℝ} (hv : 0 < v) (x : Plane) :
    backwardD r d u s (t,v • x) = backwardD r d u s (t,x) := by
  unfold backwardD
  rw [branch_smul _ _ _ _ hv,fderiv_homogeneous _ (fun t ht x => branch_smul _ _ _ _ ht x) _ hv]

set_option maxHeartbeats 1000000 in
noncomputable def rate {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ℝ × Plane → V) (z : ℝ × Plane) : V :=
  fderiv ℝ f z (1,0)

set_option maxHeartbeats 1000000 in
theorem rate_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ × Plane → V} {z : ℝ × Plane}
    (hf : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (rate f) z :=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

set_option maxHeartbeats 1000000 in
theorem time_derivative {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ × Plane → V} {z : ℝ × Plane}
    (hf : ContDiffAt ℝ ∞ f z) : HasDerivAt (fun t => f (t,z.2)) (rate f z) z.1 := by
  have hinc : HasDerivAt (fun t : ℝ => (t,z.2)) (1,0) z.1 := (hasDerivAt_id _).prodMk (hasDerivAt_const ..)
  have h := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z.1 hinc
  exact h

set_option maxHeartbeats 1000000 in
private theorem uniform_homogeneous {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Side → ℝ × Plane → V) (hs : ∀ s t, t ∈ Icc (-1:ℝ) 1 → ∀ x : Plane, x ≠ 0 → ContDiffAt ℝ ∞ (f s) (t,x))
    (hh : ∀ s t (k : ℝ), 0 < k → ∀ x : Plane, f s (t,k • x) = f s (t,x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t, t ∈ Icc (-1:ℝ) 1 → ∀ x : Plane, x ≠ 0 → ‖f s (t,x)‖ ≤ C ∧ ‖rate (f s) (t,x)‖ ≤ C := by
  let S := (Icc (-1:ℝ) 1) ×ˢ sphere (0:Plane) 1
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_sphere _ _)
  have hbound (s : Side) : ∃ C : ℝ, ∀ z ∈ S, ‖(f s z,rate (f s) z)‖≤C := by
    apply hS.exists_bound_of_continuousOn
    intro z hz
    have hz0 : z.2 ≠ 0 := by intro h; have hh := hz.2; simp [h] at hh
    have hf := hs s z.1 hz.1 z.2 hz0
    exact (hf.prodMk (rate_smooth hf)).continuousAt.continuousWithinAt
  choose C hC using hbound
  refine ⟨∑ s : Side, |C s|,Finset.sum_nonneg (fun _ _ => abs_nonneg _),fun s t ht x hx => ?_⟩
  have hn := direction_norm hx
  have hn0 : direction x ≠ 0 := by intro h; simp [h] at hn
  have hmax := hC s (t,direction x) ⟨ht,by simpa [mem_sphere] using hn⟩
  rw [Prod.norm_def] at hmax
  have hOne : C s ≤ ∑ s : Side, |C s| := (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (C i)) (Finset.mem_univ s))
  have he (v : ℝ) : f s (v,direction x) = f s (v,x) := hh s v ‖x‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr hx)) x
  have hder (y : Plane) (hy : y≠0) := time_derivative (hs s t ht y hy)
  have hrate : rate (f s) (t,direction x)=rate (f s) (t,x) :=
    ((hder (direction x) hn0).congr_of_eventuallyEq (Eventually.of_forall fun v => (he v).symm)).unique (hder x hx)
  rw [he,hrate] at hmax
  exact ⟨(le_max_left ..).trans (hmax.trans hOne),(le_max_right ..).trans (hmax.trans hOne)⟩

set_option maxHeartbeats 1000000 in
private theorem cone_pos_scale {u : Fin 3 → Plane} {s : Side} {x : Plane} (hx : x ∈ interior (sideCone u s)) {k : ℝ} (hk : 0<k) : k • x ∈ interior (sideCone u s) := by
  have hsub : (fun y : Plane => k • y) '' interior (sideCone u s) ⊆ sideCone u s :=
    fun _ ⟨y,hy,he⟩ => he ▸ sideCone_smul (interior_subset hy) hk.le
  exact interior_maximal hsub ((isOpenMap_smul₀ hk.ne') _ isOpen_interior) (mem_image_of_mem _ hx)

set_option maxHeartbeats 1000000 in
theorem deformation_coeffs {r d t : ℝ} (hr : r ∈ Ioo rLo rHi) (ht : r+d*t ∈ Ioo rLo rHi)
    {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) (s : Side) {x : Plane} (hx : x ∈ interior (sideCone u s)) :
    (deformation hr d t hu).jac x=jacBranch r d u s (t,x) ∧
    (deformation hr d t hu).inverseSpatial x=backwardD r d u s (t,x) := by
  let v := r+d*t
  let T := deformation hr d t hu
  have he : clipped r d t=v := clip_eq ⟨ht.1.le,ht.2.le⟩
  have hF (y : Plane) (hy : y ∈ sideCone u s) : T.map y = branch r v u s y := by
    change radialMap _ (circularHexagon (clipped r d t) u) y=_
    rw [he]; exact radialMap_eq_branch ⟨hr.1.le,hr.2.le⟩ ⟨ht.1.le,ht.2.le⟩ hu hy
  have hB (y : Plane) (hy : y ∈ sideCone u s) : T.map.symm y = branch v r u s y := by
    change radialMap (circularHexagon (clipped r d t) u) _ y=_
    rw [he]; exact radialMap_eq_branch ⟨ht.1.le,ht.2.le⟩ ⟨hr.1.le,hr.2.le⟩ hu hy
  have hF' : (T.map : Plane → Plane) =ᶠ[𝓝 x] branch r v u s := mem_of_superset (isOpen_interior.mem_nhds hx) (fun y hy => hF y (interior_subset hy))
  have hp (w : ℝ) (hw : w ∈ Ioo rLo rHi) : 0 < circleRadius (sideCenter w u s) (direction x) := circleRadius_pos
    (by simpa [mem_ball] using (side_sector hw.1.le hw.2.le hu s).1) _
  have hTx : T.map x ∈ interior (sideCone u s) := (hF x (interior_subset hx)).symm ▸ cone_pos_scale hx (div_pos (hp v ht) (hp r hr))
  have hB' : (T.map.symm : Plane → Plane) =ᶠ[𝓝 (T.map x)] branch v r u s := mem_of_superset (isOpen_interior.mem_nhds hTx) (fun y hy => hB y (interior_subset hy))
  refine ⟨congrArg (fun A : Plane →L[ℝ] Plane => |A.det|) hF'.fderiv_eq,?_⟩
  change fderiv ℝ T.map.symm (T.map x)=fderiv ℝ (branch v r u s) (branch r v u s x)
  rw [hB'.fderiv_eq,hF x (interior_subset hx)]

set_option maxHeartbeats 1000000 in
noncomputable def jacobianRate {r : ℝ} (hr : r ∈ Ioo rLo rHi) (d t : ℝ) {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) (x : Plane) :=
  (regular u).indicator (fun y => deriv (fun v => (deformation hr d v hu).jac y) t) x

set_option maxHeartbeats 1000000 in
noncomputable def inverseRate {r : ℝ} (hr : r ∈ Ioo rLo rHi) (d t : ℝ) {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) (x : Plane) :=
  (regular u).indicator (fun y => deriv (fun v => (deformation hr d v hu).inverseSpatial y) t) x

set_option maxHeartbeats 1000000 in
theorem rate_agreement {r d t : ℝ} (hr : r ∈ Ioo rLo rHi) (ht : r+d*t ∈ Ioo rLo rHi)
    {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) (s : Side) {x : Plane} (hx : x ∈ interior (sideCone u s)) (hx0 : x≠0) :
    HasDerivAt (fun v => (deformation hr d v hu).jac x) (rate (jacBranch r d u s) (t,x)) t ∧
    HasDerivAt (fun v => (deformation hr d v hu).inverseSpatial x) (rate (backwardD r d u s) (t,x)) t := by
  have hmem : ∀ᶠ v in 𝓝 t, r+d*v ∈ Ioo rLo rHi := (show Continuous (fun v : ℝ => r+d*v) by fun_prop).continuousAt (isOpen_Ioo.mem_nhds ht)
  exact ⟨(time_derivative (jacBranch_smooth hr ht hx0 hu s)).congr_of_eventuallyEq (hmem.mono fun v hv => (deformation_coeffs hr hv hu s hx).1),
    (time_derivative (backwardD_smooth hr ht hx0 hu s)).congr_of_eventuallyEq (hmem.mono fun v hv => (deformation_coeffs hr hv hu s hx).2)⟩

set_option maxHeartbeats 1000000 in
theorem measurable_rates {r d t : ℝ} (hr : r ∈ Ioo rLo rHi) (ht : r+d*t ∈ Ioo rLo rHi)
    {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) : Measurable (jacobianRate hr d t hu) ∧ Measurable (inverseRate hr d t hu) := by
  classical
  let j := fun x : Plane => deriv (fun v => (deformation hr d v hu).jac x) t
  let b := fun x : Plane => deriv (fun v => (deformation hr d v hu).inverseSpatial x) t
  have hc : ContinuousOn (fun x => (j x,b x)) (regular u) := by
    intro x hx
    obtain ⟨s,hs⟩ := mem_iUnion.mp hx.1
    have hnear : ∀ᶠ y : Plane in 𝓝 x, y ∈ interior (sideCone u s) ∧ y ≠ 0 := by
      have hA : ∀ᶠ y : Plane in 𝓝 x, y ∈ interior (sideCone u s) := isOpen_interior.mem_nhds hs
      exact hA.and (eventually_ne_nhds (show x ≠ 0 from hx.2))
    have had : ContinuousAt (fun y : Plane => (rate (jacBranch r d u s) (t,y),rate (backwardD r d u s) (t,y))) x :=
      ((rate_smooth (jacBranch_smooth (d:=d) (z:=(t,x)) hr ht hx.2 hu s)).continuousAt.prodMk
        (rate_smooth (backwardD_smooth (d:=d) (z:=(t,x)) hr ht hx.2 hu s)).continuousAt).comp (continuousAt_const.prodMk continuousAt_id)
    apply had.congr_of_eventuallyEq _ |>.continuousWithinAt
    filter_upwards [hnear] with y hy
    exact Prod.ext (rate_agreement hr ht hu s hy.1 hy.2).1.deriv (rate_agreement hr ht hu s hy.1 hy.2).2.deriv
  exact ⟨hc.fst.measurable_piecewise continuousOn_const (regular_open u).measurableSet,
    hc.snd.measurable_piecewise continuousOn_const (regular_open u).measurableSet⟩

set_option maxHeartbeats 1000000 in
theorem deformation_uniform_rates {r d : ℝ} (hr : r ∈ Ioo rLo rHi) (hw : Window r d) {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x : Plane ∂volume, ∀ t ∈ ball (0:ℝ) 1,
      HasDerivAt (fun v => (deformation hr d v hu).jac x) (jacobianRate hr d t hu x) t ∧
      HasDerivAt (fun v => (deformation hr d v hu).inverseSpatial x) (inverseRate hr d t hu x) t ∧
      |(deformation hr d t hu).jac x| ≤ C ∧ |jacobianRate hr d t hu x| ≤ C ∧
      ‖(deformation hr d t hu).inverseSpatial x‖ ≤ C ∧ ‖inverseRate hr d t hu x‖ ≤ C := by
  obtain ⟨J,hJ,hj⟩ := uniform_homogeneous (jacBranch r d u) (fun s t ht x hx => jacBranch_smooth hr (hw t ht) hx hu s)
    (fun s t k hk x => jacBranch_homogeneous r d u s t hk x)
  obtain ⟨B,hB,hb⟩ := uniform_homogeneous (backwardD r d u) (fun s t ht x hx => backwardD_smooth hr (hw t ht) hx hu s)
    (fun s t k hk x => backwardD_homogeneous r d u s t hk x)
  refine ⟨max J B,hJ.trans (le_max_left ..),?_⟩
  filter_upwards [regular_ae hu] with x hx
  obtain ⟨s,hs⟩ := mem_iUnion.mp hx.1
  intro t ht
  have hi : t ∈ Icc (-1:ℝ) 1 := by simpa [mem_ball,Real.dist_eq,abs_lt] using show -1 ≤ t ∧ t ≤ 1 from
    ⟨(abs_lt.mp (show |t|<1 by simpa [mem_ball,Real.dist_eq] using ht)).1.le,(abs_lt.mp (show |t|<1 by simpa [mem_ball,Real.dist_eq] using ht)).2.le⟩
  obtain ⟨hj',hb'⟩ := rate_agreement hr (hw t hi) hu s hs hx.2
  have heqj : jacobianRate hr d t hu x = rate (jacBranch r d u s) (t,x) := by simpa [jacobianRate,hx] using hj'.deriv
  have heqb : inverseRate hr d t hu x = rate (backwardD r d u s) (t,x) := by simpa [inverseRate,hx] using hb'.deriv
  obtain ⟨he1,he2⟩ := deformation_coeffs hr (hw t hi) hu s hs
  rw [heqj,heqb]
  refine ⟨hj',hb',?_,?_,?_,?_⟩
  · rw [he1,← Real.norm_eq_abs]; exact (hj s t hi x hx.2).1.trans (le_max_left ..)
  · rw [← Real.norm_eq_abs]; exact (hj s t hi x hx.2).2.trans (le_max_left ..)
  · rw [he2]; exact (hb s t hi x hx.2).1.trans (le_max_right ..)
  · exact (hb s t hi x hx.2).2.trans (le_max_right ..)

set_option maxHeartbeats 1000000 in
theorem hexagon_ground_state_upper_test {r d p : ℝ} (hr : r ∈ Ioo rLo rHi) (hw : Window r d) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) (hp : 1 < p) {f : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ}
    (hz : ZeroTraceTrial (circularHexagon r u) p f G) (hm : Measurable G) (hmass : (∫ x, |f x|^p)=1)
    (hen : (∫ x, ‖G x‖^p)=firstEigenvalue (circularHexagon r u) p) :
    SpectralUpperTest (circularHexagon r u) p (fun t => deformation hr d t hu)
      ((∫ x, jacobianRate hr d 0 hu x * ‖G x‖^p + p*‖G x‖^(p-2)*inner ℝ ((InnerProductSpace.toDual ℝ Plane).symm (G x))
        (materialVector (G x) (inverseRate hr d 0 hu x))) -firstEigenvalue (circularHexagon r u) p * (∫ x, jacobianRate hr d 0 hu x * |f x|^p)) := by
  obtain ⟨C,hC,hreg⟩ := deformation_uniform_rates hr hw hu
  have hK := hexagon_gaugeBody hr.1.le hr.2.le hu
  have hmeas := measurable_rates hr (t:=0) (d:=d) (by simpa using hr) hu
  exact upper_test_of_coefficient_rates ((isCompact_closedBall (0:Plane) 1).of_isClosed_subset hK.closed hK.outer) hp hC _
    (deformation_zero hr d hu) hz hm hmass hen _ _ hmeas.1 hmeas.2 hreg

end BlaschkeLebesgue.HexagonCoefficients

end

section

open Set Metric Filter OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.Caps BlaschkeLebesgue.CircleReflection BlaschkeLebesgue.CircleSpeeds BlaschkeLebesgue.CircularHexagons

open BlaschkeLebesgue.CircularSectors BlaschkeLebesgue.CircleRadii BlaschkeLebesgue.RadialDeformation BlaschkeLebesgue.HexagonCoefficients

open scoped Topology

namespace BlaschkeLebesgue.HexagonBoundaryVelocity

theorem boundary_velocity {r : ℝ} (hr : r ∈ Ioo rLo rHi) (d : ℝ) {u : Fin 3 → Plane} (hu : IsEquilateralFrame u)
    (s : Side) {x : Plane} (hx : x ∈ sideArc r u s) :
    let T := fun t : ℝ => (deformation hr d t hu).map x
    let c := sideCenter r u s
    let w := centerVelocity r (u s.val.1) (-u s.val.2)
    DifferentiableAt ℝ T 0 ∧ inner ℝ (deriv T 0) (x-c) = d * inner ℝ w (x-c) := by
  let c := sideCenter r u s
  have hz : ‖c‖<1 := by simpa [c,mem_ball] using (side_sector hr.1.le hr.2.le hu s).1
  have hx0 : x ≠ 0 := by intro h; have hh := mem_sphere.mp hx.2; rw [h,dist_zero_left] at hh; exact hz.ne hh
  let n := direction x
  let ρ := fun v => circleRadius (sideCenter v u s) n
  have hr0 := BlaschkeLebesgue.Caps.minRadius_pos.trans hr.1
  have hr1 : r < 1 := by have := hr.2; dsimp [rHi] at this; linarith
  have hc : x ∈ sideCone u s := wedge_eq_sideCone hr0 hr1 u s ▸ hx.1
  have hfront : x ∈ frontier (circularHexagon r u) := by rw [frontier_hexagon hr.1.le hr.2.le hu]; exact mem_iUnion.mpr ⟨s,hx⟩
  have hK := hexagon_gaugeBody hr.1.le hr.2.le hu
  have hg := (gauge_eq_one_iff_mem_frontier hK.convex hK.zero_nhds).mpr hfront
  have hg' := gauge_eq_radial hr.1.le hr.2.le hu hc hx0
  have hpos : 0 < ρ r := circleRadius_pos hz _
  have hsize : ‖x‖=ρ r := by apply (div_eq_one_iff_eq hpos.ne').mp; exact hg'.symm.trans hg
  have hxR : ρ r • n=x := hsize ▸ norm_smul_direction x
  have him : ∀ᶠ y in 𝓝 (0:ℝ), r+d*y ∈ Ioo rLo rHi :=
    (show Continuous (fun t : ℝ => r+d*t) by fun_prop).continuousAt (isOpen_Ioo.mem_nhds (by simpa using hr))
  have hcomp : (fun y : ℝ => (deformation hr d y hu).map x) =ᶠ[𝓝 0] (fun y => ρ (r+d*y) • n) := by
    filter_upwards [him] with y hy
    change radialMap (circularHexagon r u) (circularHexagon (clipped r d y) u) x=_
    rw [clip_eq ⟨hy.1.le,hy.2.le⟩,radialMap_eq_branch ⟨hr.1.le,hr.2.le⟩ ⟨hy.1.le,hy.2.le⟩ hu hc]
    change (ρ (r+d*y)/ρ r) • x = _
    conv_lhs => rw [← hxR]
    rw [smul_smul,div_mul_cancel₀ _ hpos.ne']
  obtain ⟨hρ,hN⟩ := radial_velocity_normal hr.1 hr.2 hu s (direction_norm hx0)
  have hρ' : HasDerivAt (fun t => ρ t • n) (deriv ρ r • n) (r+d*0) := by simpa [ρ,n] using hρ
  have hscalar : HasDerivAt (fun t : ℝ => r+d*t) d 0 := by simpa using ((hasDerivAt_id (0:ℝ)).const_mul d).const_add r
  have htotal : HasDerivAt (fun y : ℝ => ρ (r+d*y) • n) (d • (deriv ρ r • n)) 0 := by
    change HasDerivAt ((fun t => ρ t • n) ∘ fun y : ℝ => r+d*y) (d • (deriv ρ r • n)) 0
    apply HasDerivAt.scomp 0 _ hscalar
    exact hρ'
  have hT := htotal.congr_of_eventuallyEq hcomp
  refine ⟨hT.differentiableAt,?_⟩
  rw [hT.deriv,real_inner_smul_left]
  congr 1
  change inner ℝ (deriv ρ r • n) (ρ r • n-c) = inner ℝ _ (ρ r • n-c) at hN
  simpa only [hxR] using hN

end BlaschkeLebesgue.HexagonBoundaryVelocity

end

section

open Set Metric Filter OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.Caps BlaschkeLebesgue.H2Endpoints BlaschkeLebesgue.CircularHexagons BlaschkeLebesgue.CircularSectors

open scoped Topology

namespace BlaschkeLebesgue.HexagonContinuity

theorem continuous_sideCenter (u : Fin 3 → Plane) (s : Side) : Continuous (fun r : ℝ => sideCenter r u s) := by
  have h (r : ℝ) : 3*chordSq (1-r) r ≠ 0 := by dsimp [chordSq]; nlinarith [sq_nonneg (r-1/2)]
  unfold sideCenter arcCenter point arcOffset chordSq
  unfold chordSq at h
  fun_prop (disch := first | exact h _ | exact h | norm_num)

theorem eigenvalue_of_shrink {S T : Set Plane} (hi : (interior S).Nonempty) {t : ℝ} (ht : 0 < t)
    (hmap : ∀ x ∈ S, t • x ∈ T) (p : ℝ) : firstEigenvalue T p ≤ (t⁻¹)^p * firstEigenvalue S p := by
  let e := Homeomorph.smulOfNeZero (α := Plane) t⁻¹ (inv_ne_zero ht.ne')
  have hsub : e ⁻¹' S ⊆ T := by
    intro x hx
    have h := hmap (t⁻¹ • x) hx
    simpa [smul_smul,ht.ne'] using h
  have hi' : (interior (e ⁻¹' S)).Nonempty := by
    rw [← e.preimage_interior]; exact hi.preimage e.surjective
  exact (eigenvalue_antitone hsub hi' p).trans (dilate_eigenvalue_le hi (inv_pos.mpr ht) p)

private theorem shrink_norm {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (x c : Plane) :
    dist (t • x) c ≤ t * dist x c + (1-t) * ‖c‖ := by
  have he : t • x - c = t • (x-c) + (1-t) • (-c) := by module
  simpa only [dist_eq_norm,he,norm_smul_of_nonneg ht,norm_smul_of_nonneg (sub_nonneg.mpr ht1),norm_neg]
    using norm_add_le (t • (x-c)) ((1-t) • (-c))

theorem eventually_mutual_shrink {r₀ : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r₀) (hhi : r₀ ≤ 1/2)
    {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    ∀ᶠ r : ℝ in 𝓝[Icc (1-1/Real.sqrt 3) (1/2)] r₀,
      (∀ x ∈ circularHexagon r₀ u, t • x ∈ circularHexagon r u) ∧
      (∀ x ∈ circularHexagon r u, t • x ∈ circularHexagon r₀ u) := by
  have near (s : Side) : ∀ᶠ r : ℝ in 𝓝 r₀,
      dist (sideCenter r u s) (sideCenter r₀ u s) < (1-t)*(1-‖sideCenter r₀ u s‖) := by
    have hs := (side_sector hlo hhi hu s).1
    rw [mem_ball,dist_zero_left] at hs
    exact (continuous_sideCenter u s).continuousAt.tendsto.eventually
      (ball_mem_nhds _ (mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hs)))
  filter_upwards [(eventually_all.mpr near).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with r hr hR
  rw [hexagon_eq_disks hlo hhi hu,hexagon_eq_disks hR.1 hR.2 hu]
  constructor
  · intro x hx
    apply mem_iInter.mpr
    intro s
    have hh := shrink_norm ht.le ht1.le x (sideCenter r₀ u s)
    have hx' : dist x (sideCenter r₀ u s) ≤1 := mem_iInter.mp hx s
    have htri := dist_triangle (t • x) (sideCenter r₀ u s) (sideCenter r u s)
    rw [dist_comm (sideCenter r₀ u s) (sideCenter r u s)] at htri
    apply mem_closedBall.mpr
    nlinarith only [hh,htri,hr s,mul_le_mul_of_nonneg_left hx' ht.le]
  · intro x hx
    apply mem_iInter.mpr
    intro s
    have hx' : dist x (sideCenter r u s) ≤1 := mem_iInter.mp hx s
    have htri := dist_triangle x (sideCenter r u s) (sideCenter r₀ u s)
    have hi : dist x (sideCenter r₀ u s) ≤ 1 + dist (sideCenter r u s) (sideCenter r₀ u s) := by linarith
    apply mem_closedBall.mpr
    nlinarith only [shrink_norm ht.le ht1.le x (sideCenter r₀ u s),hr s,mul_le_mul_of_nonneg_left hi ht.le,
      mul_nonneg (sub_nonneg.mpr ht1.le) (dist_nonneg (x := sideCenter r u s) (y := sideCenter r₀ u s))]

theorem continuousOn_hexagon_eigenvalue {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) (p : ℝ) :
    ContinuousOn (fun r => firstEigenvalue (circularHexagon r u) p) (Icc (1-1/Real.sqrt 3) (1/2)) := by
  intro r₀ hr₀
  let F := fun r => firstEigenvalue (circularHexagon r u) p
  let v := F r₀
  change Tendsto F _ (𝓝 v)
  have hi {r : ℝ} (hr : r ∈ Icc (1-1/Real.sqrt 3) (1/2)) : (interior (circularHexagon r u)).Nonempty := by
    rw [hexagon_interior_eq_balls hr.1 hr.2 hu]
    exact ⟨0,mem_iInter.mpr fun s => (side_sector hr.1 hr.2 hu s).1⟩
  have near {t : ℝ} (ht : 0 < t) (ht1 : t < 1) : ∀ᶠ r : ℝ in 𝓝[Icc (1-1/Real.sqrt 3) (1/2)] r₀,
      F r ≤ (t⁻¹)^p*v ∧ v/(t⁻¹)^p ≤ F r := by
    filter_upwards [eventually_mutual_shrink hr₀.1 hr₀.2 hu ht ht1,self_mem_nhdsWithin] with r hh hr
    exact ⟨eigenvalue_of_shrink (hi hr₀) ht hh.1 p,(div_le_iff₀ (Real.rpow_pos_of_pos (inv_pos.mpr ht) _)).mpr
      (by rw [mul_comm]; exact eigenvalue_of_shrink (hi hr) ht hh.2 p)⟩
  have hc : ContinuousAt (fun t : ℝ => (t⁻¹)^p) 1 := by fun_prop (disch := norm_num)
  have hlim : Tendsto (fun t : ℝ => (t⁻¹)^p) (𝓝[<] (1:ℝ)) (𝓝 1) := by simpa using hc.continuousWithinAt (s := Iio (1:ℝ)) |>.tendsto
  have A : Tendsto (fun t : ℝ => (t⁻¹)^p*v) (𝓝[<] (1:ℝ)) (𝓝 v) := by
    simpa only [one_mul] using hlim.mul_const v
  have B : Tendsto (fun t : ℝ => v/(t⁻¹)^p) (𝓝[<] (1:ℝ)) (𝓝 v) := by
    have hh := (tendsto_const_nhds (x := v)).div hlim one_ne_zero
    change Tendsto (fun t : ℝ => v/(t⁻¹)^p) _ (𝓝 (v/1)) at hh
    simpa only [div_one] using hh
  have hpos : ∀ᶠ t : ℝ in 𝓝[<] (1:ℝ), 0 < t := (lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨t,ha',ht,hlt⟩ := ((B.eventually_const_lt ha).and (hpos.and self_mem_nhdsWithin)).exists
    exact (near ht hlt).mono fun r hr => ha'.trans_le hr.2
  · intro b hb
    obtain ⟨t,hb',ht,hlt⟩ := ((A.eventually_lt_const hb).and (hpos.and self_mem_nhdsWithin)).exists
    exact (near ht hlt).mono fun r hr => hr.1.trans_lt hb'

theorem H2_of_hexagon_antitone_open (h : ∀ u : Fin 3 → Plane, IsEquilateralFrame u → ∀ p : ℝ, 1 < p →
    AntitoneOn (fun r => firstEigenvalue (circularHexagon r u) p) (Ioo (1-1/Real.sqrt 3) (1/2))) : H2 := by
  apply H2_of_hexagon_comparison
  intro u hu p hp r hlow hhi
  let F := fun s => firstEigenvalue (circularHexagon s u) p
  let a := 1-1/Real.sqrt 3
  have hc : ContinuousWithinAt F (Ioo a r) a :=
    (continuousOn_hexagon_eigenvalue hu p a (show a ∈ Icc a (1/2) from ⟨le_rfl,(hlow.trans hhi).le⟩)).mono
      (fun x hx => ⟨hx.1.le,(hx.2.trans hhi).le⟩)
  have hne : (𝓝[Ioo a r] a).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT hlow]; infer_instance
  apply ge_of_tendsto hc.tendsto
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact h u hu p hp ⟨hx.1,hx.2.trans hhi⟩ ⟨hlow,hhi⟩ hx.2.le

theorem H2_of_hexagon_right_slopes (h : ∀ u : Fin 3 → Plane, IsEquilateralFrame u → ∀ p : ℝ, 1 < p →
    ∀ x ∈ Ioo (1-1/Real.sqrt 3) (1/2), ∀ ε : ℝ, 0 < ε → ∃ᶠ z in 𝓝[>] x,
    slope (fun r => firstEigenvalue (circularHexagon r u) p) x z < ε) : H2 := by
  apply H2_of_hexagon_antitone_open
  intro u hu p hp a ha b hb hab
  let F := fun r => firstEigenvalue (circularHexagon r u) p
  have hc : ContinuousOn F (Icc a b) := (continuousOn_hexagon_eigenvalue hu p).mono
    (fun x hx => ⟨ha.1.le.trans hx.1,hx.2.trans hb.2.le⟩)
  exact image_le_of_liminf_slope_right_le_deriv_boundary (f := F) (B := fun _ => F a) (B' := fun _ => 0)
    hc le_rfl continuousOn_const (fun _ _ => hasDerivWithinAt_const ..)
    (fun x hx => h u hu p hp x ⟨ha.1.trans_le hx.1,hx.2.trans hb.2⟩) ⟨hab,le_rfl⟩

end BlaschkeLebesgue.HexagonContinuity

end

section

open Set Metric Filter MeasureTheory OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.Caps BlaschkeLebesgue.CircularHexagons BlaschkeLebesgue.RadialDeformation

open BlaschkeLebesgue.HexagonCoefficients BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.GroundStateExistence

open scoped Topology

namespace BlaschkeLebesgue.HexagonShapeBound

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
noncomputable def bulkStress {r : ℝ} (hr : r ∈ Ioo rLo rHi) (d : ℝ) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) (p : ℝ) (f : Plane → ℝ) (G : Plane → Plane →L[ℝ] ℝ) : ℝ :=
  (∫ x, jacobianRate hr d 0 hu x*‖G x‖^p+p*‖G x‖^(p-2)*inner ℝ ((InnerProductSpace.toDual ℝ Plane).symm (G x))
    (materialVector (G x) (inverseRate hr d 0 hu x))) - firstEigenvalue (circularHexagon r u) p*(∫ x, jacobianRate hr d 0 hu x*|f x|^p)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
structure GroundData (K : Set Plane) (p : ℝ) (f : Plane → ℝ) (G : Plane → Plane →L[ℝ] ℝ) : Prop where
  measurable_function : Measurable f
  measurable_gradient : Measurable G
  zero_trace : ZeroTraceTrial K p f G
  unit_mass : (∫ x, |f x|^p)=1
  minimal_energy : (∫ x, ‖G x‖^p)=firstEigenvalue K p
  weak_equation : ∀ (v : Plane → ℝ) (H : Plane → Plane →L[ℝ] ℝ), ZeroTraceTrial K p v H → Measurable v → Measurable H →
    (∫ x, ‖G x‖^(p-2)*inner ℝ ((InnerProductSpace.toDual ℝ Plane).symm (G x)) ((InnerProductSpace.toDual ℝ Plane).symm (H x))) =
    firstEigenvalue K p*(∫ x, |f x|^(p-2)*(f x*v x))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
private theorem rescale_slope {a v r z d ε : ℝ} (hd : 0<d) (hz : r<z) (h : a/((z-r)/d)<v+d*ε) : a/(z-r)<v/d+ε := by
  rw [div_lt_iff₀ (div_pos (sub_pos.mpr hz) hd)] at h
  rw [div_lt_iff₀ (sub_pos.mpr hz)]
  convert h using 1
  field_simp

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
private theorem radius_upper_slope {K : ℝ → Set Plane} {T : ℝ → Deformation} {r d p v : ℝ}
    (hT : SpectralUpperTest (K r) p T v) (hd : 0<d)
    (hdom : ∀ t ∈ Icc (-1:ℝ) 1, (T t).map '' K r=K (r+d*t)) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ z : ℝ in 𝓝[>] r, slope (fun t => firstEigenvalue (K t) p) r z < v/d+ε := by
  have hR := hT.right_slope (d*ε) (mul_pos hd hε)
  let τ := fun z : ℝ => (z-r)/d
  have ht : Tendsto τ (𝓝[>] r) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : ContinuousAt τ r := by dsimp [τ]; fun_prop
      simpa [τ] using hc.continuousWithinAt (s:=Ioi r) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with z hz using div_pos (sub_pos.mpr hz) hd
  have hsmall : ∀ᶠ z : ℝ in 𝓝[>] r, τ z ∈ ball (0:ℝ) 1 := (ht.mono_right nhdsWithin_le_nhds) (ball_mem_nhds _ zero_lt_one)
  filter_upwards [ht hR,hsmall,self_mem_nhdsWithin] with z hz hs hzr
  have htpos : 0<τ z := div_pos (sub_pos.mpr hzr) hd
  have ht1 : τ z < 1 := by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos htpos] at hs; exact hs
  have hτ : r+d*τ z=z := by dsimp [τ]; field_simp; ring
  change (firstEigenvalue ((T (τ z)).map '' K r) p-firstEigenvalue (K r) p)/τ z < v +d*ε at hz
  rw [hdom (τ z) ⟨by linarith,ht1.le⟩,hτ] at hz
  rw [slope_def_field]
  change (firstEigenvalue (K z) p-firstEigenvalue (K r) p)/τ z < v+d*ε at hz
  exact rescale_slope hd hzr hz

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem upper_slope_of_ground_data {r d p : ℝ} (hr : r ∈ Ioo rLo rHi) (hd : 0 < d) (hw : Window r d)
    {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) (hp : 1 < p) {f : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ}
    (h : GroundData (circularHexagon r u) p f G) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ z : ℝ in 𝓝[>] r, slope (fun t => firstEigenvalue (circularHexagon t u) p) r z < bulkStress hr d hu p f G/d + ε := by
  apply radius_upper_slope (T:=fun t => deformation hr d t hu) _ hd _ ε hε
  · exact hexagon_ground_state_upper_test hr hw hu hp h.zero_trace h.measurable_gradient h.unit_mass h.minimal_energy
  · exact fun _ ht => deformation_image hr hw ht hu

end BlaschkeLebesgue.HexagonShapeBound

end

section

open Set Metric Filter MeasureTheory OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.Caps BlaschkeLebesgue.CircularSectors BlaschkeLebesgue.CircleRadii

open BlaschkeLebesgue.RadialDeformation BlaschkeLebesgue.HexagonCoefficients

open BlaschkeLebesgue.HexagonShapeBound BlaschkeLebesgue.CircularHexagons

open BlaschkeLebesgue.ShapeVariation

open scoped Topology ContDiff

namespace BlaschkeLebesgue.HexagonStressTensor

set_option maxHeartbeats 1000000 in
theorem mixed_shape_derivative {F : ℝ × Plane → Plane} {x : Plane}
    (hF : ContDiffAt ℝ ∞ F (0,x)) (hnear : ∀ᶠ t : ℝ in 𝓝 0, DifferentiableAt ℝ F (t,x)) :
    HasDerivAt (fun t : ℝ => fderiv ℝ (fun y => F (t,y)) x)
      (fderiv ℝ (fun y => rate F (0,y)) x) 0 := by
  let L := ContinuousLinearMap.inr ℝ ℝ Plane
  let U : ℝ × Plane := (1,0)
  let P := (ContinuousLinearMap.compL ℝ Plane (ℝ × Plane) Plane).flip L
  let Q := ContinuousLinearMap.apply ℝ Plane U
  let A := fderiv ℝ F
  let H := fderiv ℝ A (0,x)
  have hA := ((hF.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have htime : HasDerivAt (fun t : ℝ => A (t,x)) (H U) 0 :=
    hA.comp_hasDerivAt 0 ((hasDerivAt_id _).prodMk (hasDerivAt_const ..))
  have hspace : HasFDerivAt (fun y : Plane => rate F (0,y)) (Q.comp (H.comp L)) x :=
    Q.hasFDerivAt.comp x (hA.comp x (hasFDerivAt_prodMk_right _ _))
  have hcomm : P (H U) = Q.comp (H.comp L) := by
    apply ContinuousLinearMap.ext
    intro v
    exact hF.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top) U (L v)
  rw [hspace.fderiv,← hcomm]
  apply (P.hasFDerivAt.comp_hasDerivAt 0 htime).congr_of_eventuallyEq
  filter_upwards [hnear] with t ht
  exact (ht.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv

set_option maxHeartbeats 1000000 in
theorem hasDerivAt_abs_det {A : ℝ → Plane →L[ℝ] Plane} {V : Plane →L[ℝ] Plane}
    (hA : HasDerivAt A V 0) (h0 : A 0 = ContinuousLinearMap.id ℝ Plane) :
    HasDerivAt (fun t => |(A t).det|) (LinearMap.trace ℝ Plane V.toLinearMap) 0 := by
  let b := PiLp.basisFun 2 ℝ (Fin 2)
  let m : (Plane →L[ℝ] Plane) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    ((LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
  have hm (i j : Fin 2) : HasDerivAt (fun t => m (A t) i j) (m V i j) 0 := by
    let q : (Plane →L[ℝ] Plane) →ₗ[ℝ] ℝ := {
      toFun := fun B => m B i j
      map_add' := fun B C => by rw [map_add]; rfl
      map_smul' := fun c B => by rw [map_smul]; rfl }
    exact q.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hA
  have hdet (t : ℝ) : (A t).det = m (A t) 0 0*m (A t) 1 1-m (A t) 0 1*m (A t) 1 0 := by
    change LinearMap.det (A t).toLinearMap = _
    rw [← LinearMap.det_toMatrix b (A t).toLinearMap,Matrix.det_fin_two]; rfl
  have hM : m (A 0) = 1 := by
    rw [h0]
    exact LinearMap.toMatrix_id b
  have h := ((hm 0 0).mul (hm 1 1)).sub ((hm 0 1).mul (hm 1 0))
  simp only [hM,Matrix.one_apply_eq,Matrix.one_apply_ne (by decide : (0:Fin 2)≠1),
    Matrix.one_apply_ne (by decide : (1:Fin 2)≠0),one_mul,mul_one,zero_mul,mul_zero,add_zero,sub_zero] at h
  have htrace : LinearMap.trace ℝ Plane V.toLinearMap = m V 0 0+m V 1 1 := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace,Fin.sum_univ_two]; rfl
  have hD : HasDerivAt (fun t => (A t).det) (LinearMap.trace ℝ Plane V.toLinearMap) 0 := by
    rw [htrace]
    apply h.congr_of_eventuallyEq
    exact Eventually.of_forall hdet
  have hpos : 0 < (A 0).det := by rw [h0]; simp [ContinuousLinearMap.det]
  apply hD.congr_of_eventuallyEq
  filter_upwards [hD.continuousAt.eventually (isOpen_Ioi.mem_nhds hpos)] with t ht
  exact abs_of_pos ht

set_option maxHeartbeats 1000000 in
theorem hasDerivAt_inverse {A B : ℝ → Plane →L[ℝ] Plane} {V W : Plane →L[ℝ] Plane}
    (hA : HasDerivAt A V 0) (hB : HasDerivAt B W 0) (hA0 : A 0 = ContinuousLinearMap.id ℝ Plane)
    (hB0 : B 0 = ContinuousLinearMap.id ℝ Plane)
    (hinv : ∀ᶠ t : ℝ in 𝓝 0, (B t).comp (A t) = ContinuousLinearMap.id ℝ Plane) : W = -V := by
  have h := hB.clm_comp hA
  have hc : (fun _ : ℝ => ContinuousLinearMap.id ℝ Plane) =ᶠ[𝓝 0] (fun t => (B t).comp (A t)) := hinv.mono fun _ ht => ht.symm
  have he := (h.congr_of_eventuallyEq hc).deriv
  rw [deriv_const,hA0,hB0] at he
  simp only [ContinuousLinearMap.comp_id,ContinuousLinearMap.id_comp] at he
  exact eq_neg_of_add_eq_zero_left he.symm

set_option maxHeartbeats 1000000 in
noncomputable def velocity {r : ℝ} (hr : r ∈ Ioo rLo rHi) (d : ℝ) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) (x : Plane) : Plane := deriv (fun t => (deformation hr d t hu).map x) 0

set_option maxHeartbeats 1000000 in
theorem inverse_comp (T : Deformation) {x : Plane} (hx : x ∈ T.regular) :
    (T.inverseSpatial x).comp (fderiv ℝ T.map x) = ContinuousLinearMap.id ℝ Plane := by
  have hy := mem_image_of_mem T.map hx
  have hF := ((T.smoothOn x hx).contDiffAt (T.isOpen_regular.mem_nhds hx)).differentiableAt_one
  have hB := ((T.inverseSmoothOn _ hy).contDiffAt ((T.map.isOpenMap _ T.isOpen_regular).mem_nhds hy)).differentiableAt_one
  have h := (hB.hasFDerivAt.comp x hF.hasFDerivAt).fderiv
  change fderiv ℝ (T.map.symm ∘ T.map) x = _ at h
  rw [show (T.map.symm ∘ T.map)=id from funext T.map.symm_apply_apply,fderiv_id] at h
  exact h.symm

set_option maxHeartbeats 1000000 in
theorem local_branch {r d t : ℝ} (hr : r ∈ Ioo rLo rHi) (ht : r+d*t ∈ Ioo rLo rHi)
    {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) (s : Side) {x : Plane} (hx : x ∈ sideCone u s) :
    (deformation hr d t hu).map x = branch r (r+d*t) u s x := by
  change radialMap _ (BlaschkeLebesgue.CircularHexagons.circularHexagon (clipped r d t) u) x = _
  rw [clip_eq ⟨ht.1.le,ht.2.le⟩]
  exact radialMap_eq_branch ⟨hr.1.le,hr.2.le⟩ ⟨ht.1.le,ht.2.le⟩ hu hx

set_option maxHeartbeats 1000000 in
private theorem branch_rates {r d : ℝ} (hr : r ∈ Ioo rLo rHi) {u : Fin 3 → Plane} (hu : IsEquilateralFrame u)
    (s : Side) {x : Plane} (hx : x ∈ interior (sideCone u s)) (hx0 : x ≠ 0) :
    HasDerivAt (fun t => fderiv ℝ (deformation hr d t hu).map x) (fderiv ℝ (velocity hr d hu) x) 0 := by
  let F : ℝ × Plane → Plane := fun z => branch r (r+d*z.1) u s z.2
  have htime : ∀ᶠ t : ℝ in 𝓝 0, r+d*t ∈ Ioo rLo rHi :=
    (show Continuous (fun t : ℝ => r+d*t) by fun_prop).continuousAt (isOpen_Ioo.mem_nhds (by simpa using hr))
  have hs {t : ℝ} (ht : r+d*t ∈ Ioo rLo rHi) {y : Plane} (hy : y≠0) : ContDiffAt ℝ ∞ F (t,y) :=
    branch_param_smooth contDiffAt_const (by fun_prop) contDiffAt_snd hr ht hy hu s
  have hV : velocity hr d hu =ᶠ[𝓝 x] (fun y => rate F (0,y)) := by
    filter_upwards [isOpen_interior.mem_nhds hx,isOpen_ne.mem_nhds hx0] with y hy hy0
    have h := time_derivative (hs (t:=0) (by simpa using hr) hy0)
    exact (h.congr_of_eventuallyEq (htime.mono fun t ht => local_branch hr ht hu s (interior_subset hy))).deriv
  rw [hV.fderiv_eq]
  apply (mixed_shape_derivative (hs (by simpa using hr) hx0)
    (htime.mono fun t ht => (hs ht hx0).differentiableAt (by simp))).congr_of_eventuallyEq
  filter_upwards [htime] with t ht
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [isOpen_interior.mem_nhds hx] with y hy using local_branch hr ht hu s (interior_subset hy)

set_option maxHeartbeats 1000000 in
theorem stress_coefficients {r : ℝ} (hr : r ∈ Ioo rLo rHi) (d : ℝ) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) {x : Plane} (hx : x ∈ regular u) :
    jacobianRate hr d 0 hu x = LinearMap.trace ℝ Plane (fderiv ℝ (velocity hr d hu) x).toLinearMap ∧
    inverseRate hr d 0 hu x = - fderiv ℝ (velocity hr d hu) x := by
  obtain ⟨s,hs⟩ := mem_iUnion.mp hx.1
  let T := fun t => deformation hr d t hu
  let A := fun t => fderiv ℝ (T t).map x
  let B := fun t => (T t).inverseSpatial x
  have hA := branch_rates (d:=d) hr hu s hs hx.2
  have hB := (rate_agreement (d:=d) (t:=0) hr (by simpa using hr) hu s hs hx.2).2
  have hId : (T 0).map=Homeomorph.refl Plane := deformation_zero hr d hu
  have hA0 : A 0 = ContinuousLinearMap.id ℝ Plane := by
    change fderiv ℝ (T 0).map x = _
    rw [hId]; exact fderiv_id
  have hB0 : B 0 = ContinuousLinearMap.id ℝ Plane := by
    change fderiv ℝ (T 0).map.symm ((T 0).map x) = _
    rw [hId]; exact fderiv_id
  have hinv : ∀ᶠ t in 𝓝 (0:ℝ), (B t).comp (A t)=ContinuousLinearMap.id ℝ Plane :=
    Eventually.of_forall fun t => inverse_comp (T t) hx
  rw [jacobianRate,inverseRate,indicator_of_mem hx,indicator_of_mem hx]
  exact ⟨(hasDerivAt_abs_det hA hA0).deriv, hB.deriv.trans (hasDerivAt_inverse hA hB hA0 hB0 hinv)⟩

set_option maxHeartbeats 1000000 in
private theorem material_contraction (g : Plane →L[ℝ] ℝ) (A : Plane →L[ℝ] Plane) :
    inner ℝ ((InnerProductSpace.toDual ℝ Plane).symm g) (materialVector g (-A)) =
      -g (A ((InnerProductSpace.toDual ℝ Plane).symm g)) := by
  rw [real_inner_comm,materialVector,InnerProductSpace.toDual_symm_apply]
  simp

set_option maxHeartbeats 1000000 in
theorem bulkStress_eq_geometric {r : ℝ} (hr : r ∈ Ioo rLo rHi) (d : ℝ) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) (p : ℝ) (f : Plane → ℝ) (G : Plane → Plane →L[ℝ] ℝ) :
    let D := fun x => fderiv ℝ (velocity hr d hu) x
    let g := fun x => (InnerProductSpace.toDual ℝ Plane).symm (G x)
    bulkStress hr d hu p f G =
      (∫ x, LinearMap.trace ℝ Plane (D x).toLinearMap * ‖G x‖^p -
        p*‖G x‖^(p-2)*(G x (D x (g x)))) -
      firstEigenvalue (circularHexagon r u) p * (∫ x, LinearMap.trace ℝ Plane (D x).toLinearMap * |f x|^p) := by
  dsimp only
  unfold bulkStress
  congr 1
  · apply integral_congr_ae
    filter_upwards [regular_ae hu] with x hx
    obtain ⟨hj,hB⟩ := stress_coefficients hr d hu hx
    rw [hj,hB,material_contraction]
    ring
  · congr 1
    apply integral_congr_ae
    filter_upwards [regular_ae hu] with x hx
    rw [(stress_coefficients hr d hu hx).1]

end BlaschkeLebesgue.HexagonStressTensor

end

section

open Set Metric Filter MeasureTheory OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.Caps BlaschkeLebesgue.CircularHexagons BlaschkeLebesgue.CircularSectors

open BlaschkeLebesgue.CircleReflection BlaschkeLebesgue.HexagonCoefficients BlaschkeLebesgue.HexagonStressTensor

open BlaschkeLebesgue.HexagonBoundaryVelocity BlaschkeLebesgue.HexagonShapeBound

open OMA.R_arxiv_2011_07244_R1

namespace BlaschkeLebesgue.ReflectedBoundaryStress

private theorem spindle_closed (a b : Plane) : IsClosed (spindle a b) := by
  have h : spindle a b = ⋂ z : {z : Plane // a ∈ closedBall z 1 ∧ b ∈ closedBall z 1}, closedBall (z : Plane) 1 := by
    ext x
    simp only [mem_iInter,Subtype.forall,and_imp]
    rfl
  rw [h]
  exact isClosed_iInter fun _ => isClosed_closedBall

theorem sideArc_closed {r : ℝ} (hr : r ∈ Icc rLo rHi) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) (s : Side) : IsClosed (sideArc r u s) := by
  rw [sideArc_eq_spindle hr.1 hr.2 hu s]
  exact (spindle_closed _ _).inter isClosed_sphere

noncomputable def sideReflection (r : ℝ) (u : Fin 3 → Plane) (s : Side) : Plane ≃ᵃⁱ[ℝ] Plane :=
  bisect ((1-r) • u s.val.1) ((-r) • u s.val.2)

end BlaschkeLebesgue.ReflectedBoundaryStress

end

section

open Set Metric Filter MeasureTheory OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.Caps BlaschkeLebesgue.CircularSectors BlaschkeLebesgue.CircleReflection

open BlaschkeLebesgue.CircleSpeeds BlaschkeLebesgue.HexagonCoefficients BlaschkeLebesgue.HexagonBoundaryVelocity

open BlaschkeLebesgue.HexagonStressTensor BlaschkeLebesgue.ReflectedBoundaryStress

open scoped Topology ContDiff

namespace BlaschkeLebesgue.LocalDiskWork

noncomputable def radialField (c : Plane) (η : Plane → ℝ) (x : Plane) : Plane := η x • (x-c)

noncomputable def radialMotion (c : Plane) (η : Plane → ℝ) (t : ℝ) (x : Plane) : Plane :=
  x + t • radialField c η x

theorem radialMotion_linemap (c : Plane) (η : Plane → ℝ) (t : ℝ) (x : Plane) :
    radialMotion c η t x = AffineMap.lineMap c x (1+t*η x) := by
  rw [radialMotion,radialField,AffineMap.lineMap_apply_module',add_smul,one_smul,smul_smul]
  abel

theorem radialMotion_velocity (c : Plane) (η : Plane → ℝ) (x : Plane) :
    HasDerivAt (fun t => radialMotion c η t x) (radialField c η x) 0 := by
  simpa [radialMotion] using ((hasDerivAt_id (0:ℝ)).smul_const (radialField c η x)).const_add x

theorem disk_subset_radialMotion_image (c : Plane) {η : Plane → ℝ} (hη : Continuous η) {t : ℝ} (ht : 0≤t)
    (hN : ∀ y ∈ sphere c 1, 0≤η y) :
    closedBall c 1 ⊆ radialMotion c η t '' closedBall c 1 := by
  intro x hx
  by_cases he : x=c
  · exact ⟨c,mem_closedBall_self (by norm_num),by simp [radialMotion,radialField,he]⟩
  let ρ := dist x c
  have hρ : 0<ρ := dist_pos.mpr he
  let n := ρ⁻¹ • (x-c)
  have hn : ‖n‖=1 := by simp [n,norm_smul,← dist_eq_norm,ρ,hρ.ne']
  have hxn : ρ • n+c=x := by rw [show ρ • n=x-c from smul_inv_smul₀ hρ.ne' _,sub_add_cancel]
  let y := fun a : ℝ => a • n+c
  let f := fun a : ℝ => a*(1+t*η (y a))
  have hf : Continuous f := by dsimp [f,y]; fun_prop
  have h1 : 0≤η (y 1) := hN _ (by simp [y,hn])
  have h0 : f 0=0 := by simp [f]
  have hbig : 1≤f 1 := by dsimp [f]; nlinarith [mul_nonneg ht h1]
  obtain ⟨a,ha,hval⟩ := intermediate_value_Icc (f:=f) (zero_le_one' ℝ) hf.continuousOn
    (show ρ ∈ Icc (f 0) (f 1) from ⟨by rw [h0]; exact hρ.le,(mem_closedBall.mp hx).trans hbig⟩)
  refine ⟨y a,?_,?_⟩
  · simpa only [y,mem_closedBall,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg ha.1,hn,mul_one] using ha.2
  · rw [radialMotion_linemap,AffineMap.lineMap_apply_module']
    change (1+t*η (y a)) • ((a • n+c)-c)+c=x
    rw [add_sub_cancel_right,smul_smul,mul_comm _ a,show a*(1+t*η (y a))=ρ from hval,hxn]

theorem local_inclusion {D K U : Set Plane} (e : Plane ≃ₜ Plane)
    (hfix : ∀ x ∉ U, e x=x) (hU : ∀ x ∈ U, x ∈ K ↔ x ∈ D) (hD : D ⊆ e '' D) : K ⊆ e '' K := by
  intro y hy
  by_cases hyU : y ∈ U
  · obtain ⟨x,hx,hxy⟩ := hD ((hU y hyU).mp hy)
    have hxU : x ∈ U := by
      by_contra hn
      exact hn ((hfix x hn).symm.trans hxy ▸ hyU)
    exact ⟨x,(hU x hxU).mpr hx,hxy⟩
  · exact ⟨y,hy,hfix y hyU⟩

noncomputable def affineSpeed (r d : ℝ) (u : Fin 3 → Plane) (s : Side) (x : Plane) : ℝ :=
  d*inner ℝ (centerVelocity r (u s.val.1) (-u s.val.2)) (x-sideCenter r u s)

noncomputable def weights (r d : ℝ) (u : Fin 3 → Plane) (s : Side) (χ : Plane → ℝ) (x : Plane) : ℝ × ℝ × ℝ :=
  let E := sideReflection r u s
  let v := affineSpeed r d u s
  (χ x*v x,χ (E x)*v (E x),χ (E x)*(v x+v (E x)))

theorem outward_weights {r d : ℝ} (hr : r ∈ Ioo rLo rHi) (hd : 0<d) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) (s : Side) {χ : Plane → ℝ} (hc : ∀ x, 0≤χ x)
    (hs : ∀ x ∈ sphere (sideCenter r u s) 1, χ x≠0 →
      x∈halfArc (sideArc r u s) ((-r) • u s.val.2) ((1-r) • u s.val.1)) :
    ∀ x ∈ sphere (sideCenter r u s) 1,
      0 ≤ (weights r d u s χ x).1 ∧ 0 ≤ (weights r d u s χ x).2.1 ∧ 0 ≤ (weights r d u s χ x).2.2 := by
  let E := sideReflection r u s
  let c := sideCenter r u s
  let v := affineSpeed r d u s
  have hfix : E c=c := (side_reflection hr.1.le hr.2.le hu s).2.2.2.1
  have hpair {x : Plane} (hx : x∈sphere c 1) (hn : χ x≠0) : 0≤v x ∧ 0≤v x+v (E x) := by
    have h := side_paired_speeds hr.1 hr.2 hu s x (hs x hx hn)
    exact ⟨mul_nonneg hd.le h.1,by exact (mul_nonneg hd.le h.2).trans_eq (mul_add ..)⟩
  intro x hx
  have hy : E x∈sphere c 1 := mem_sphere.mpr (((congrArg (dist (E x)) hfix.symm).trans (E.dist_map x c)).trans hx)
  change 0≤χ x*v x ∧ 0≤χ (E x)*v (E x) ∧ 0≤χ (E x)*(v x+v (E x))
  constructor
  · by_cases hn : χ x=0
    · simp [hn]
    · exact mul_nonneg (hc x) (hpair hx hn).1
  · by_cases hn : χ (E x)=0
    · simp [hn]
    · have h := hpair hy hn
      rw [show E (E x)=x from bisect_involutive _ _ x] at h
      exact ⟨mul_nonneg (hc _) h.1,mul_nonneg (hc _) (by simpa only [add_comm (v x) (v (E x))] using h.2)⟩

theorem field_split (r d : ℝ) (u : Fin 3 → Plane) (s : Side) (χ : Plane → ℝ) (x : Plane) :
    let E := sideReflection r u s
    let c := sideCenter r u s
    let W := weights r d u s χ
    radialField c (fun y => (χ y+χ (E y))*affineSpeed r d u s y) x =
      radialField c (fun y => (W y).1) x - radialField c (fun y => (W y).2.1) x +
      radialField c (fun y => (W y).2.2) x := by
  dsimp [weights,radialField]
  module

def patch (r : ℝ) (u : Fin 3 → Plane) (s : Side) : Set Plane :=
  interior (sideWedge r u s) ∩ sideReflection r u s ⁻¹' interior (sideWedge r u s)

theorem patch_open (r : ℝ) (u : Fin 3 → Plane) (s : Side) : IsOpen (patch r u s) :=
  isOpen_interior.inter ((sideReflection r u s).continuous.isOpen_preimage _ isOpen_interior)

theorem reflected_patch {r : ℝ} {u : Fin 3 → Plane} {s : Side} {x : Plane} :
    sideReflection r u s x ∈ patch r u s ↔ x ∈ patch r u s := by
  have he : sideReflection r u s (sideReflection r u s x)=x := bisect_involutive _ _ x
  change (sideReflection r u s x ∈ interior (sideWedge r u s) ∧ sideReflection r u s (sideReflection r u s x) ∈ interior (sideWedge r u s)) ↔ (x ∈ interior (sideWedge r u s) ∧ sideReflection r u s x ∈ interior (sideWedge r u s))
  rw [he,and_comm]

theorem patch_disk {r : ℝ} (hr : r ∈ Icc rLo rHi) {u : Fin 3 → Plane} (hu : IsEquilateralFrame u)
    (s : Side) {x : Plane} (hx : x ∈ patch r u s) :
    x ∈ BlaschkeLebesgue.CircularHexagons.circularHexagon r u ↔ x ∈ closedBall (sideCenter r u s) 1 := by
  constructor
  · intro hy
    rw [hexagon_eq_disks hr.1 hr.2 hu] at hy
    exact mem_iInter.mp hy s
  · intro hy
    refine ⟨s.val.1,s.val.2,s.property,?_⟩
    rw [(side_sector hr.1 hr.2 hu s).2]
    exact ⟨interior_subset hx.1,hy⟩

theorem transfer_conjugacy {r : ℝ} (hr : r ∈ Icc rLo rHi) (d t : ℝ) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) (s : Side) (χ : Plane → ℝ) (x : Plane) :
    let E := sideReflection r u s
    let c := sideCenter r u s
    let W := weights r d u s χ
    E (radialMotion c (fun y => (W y).1) t (E x)) = radialMotion c (fun y => (W y).2.1) t x := by
  let E := sideReflection r u s
  let c := sideCenter r u s
  have hc : E c=c := (side_reflection hr.1 hr.2 hu s).2.2.2.1
  change E (radialMotion c _ t (E x))=radialMotion c _ t x
  simp only [radialMotion_linemap]
  change E.toAffineEquiv.toAffineMap (AffineMap.lineMap c (E x) _) = _
  rw [AffineMap.apply_lineMap]
  change AffineMap.lineMap (E c) (E (E x)) _=_
  rw [hc,show E (E x)=x from bisect_involutive _ _ x]
  rfl

theorem localized_normal_match {r : ℝ} (hr : r ∈ Ioo rLo rHi) (d : ℝ) {u : Fin 3 → Plane} (hu : IsEquilateralFrame u)
    (s : Side) (χ : Plane → ℝ) {x : Plane} (hx : x ∈ sideArc r u s) :
    let c := sideCenter r u s
    let Z := velocity hr d hu
    inner ℝ (χ x • Z x - radialField c (fun y => χ y*affineSpeed r d u s y) x) (x-c) = 0 := by
  dsimp only
  have h := (boundary_velocity hr d hu s hx).2
  change inner ℝ (velocity hr d hu x) (x-sideCenter r u s)=affineSpeed r d u s x at h
  have hn : ‖x-sideCenter r u s‖=1 := hx.2
  rw [radialField,inner_sub_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hn,h]
  ring

end BlaschkeLebesgue.LocalDiskWork

end

section

open Set Metric Filter MeasureTheory OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.Caps BlaschkeLebesgue.CircularSectors BlaschkeLebesgue.CircularHexagons BlaschkeLebesgue.HexagonCoefficients

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.LocalDiskWork

open scoped Topology ContDiff NNReal

namespace BlaschkeLebesgue.AmbientMotion

theorem deformation_of_small_displacement (F : Plane → Plane) (hF : ContDiff ℝ 1 F)
    (hLip : LipschitzWith (1/2) (fun x => F x-x)) :
    ∃ T : Deformation, (T.map : Plane → Plane)=F ∧ T.regular=univ := by
  let I := ContinuousLinearEquiv.refl ℝ Plane
  have happrox : ApproximatesLinearOn F (I : Plane →L[ℝ] Plane) univ (1/2) := by
    intro x _ y _
    have h := hLip.dist_le_mul x y
    rw [dist_eq_norm,dist_eq_norm] at h
    convert h using 1
    congr 1
    change F x-F y-(x-y)=(F x-x)-(F y-y)
    abel
  have hnum : Subsingleton Plane ∨ (1/2 : ℝ≥0) < ‖(I.symm : Plane →L[ℝ] Plane)‖₊⁻¹ := by
    right
    change (1/2 : ℝ≥0)< ‖ContinuousLinearMap.id ℝ Plane‖₊⁻¹
    norm_num
  let e := happrox.toHomeomorph F hnum
  have he : (e : Plane → Plane)=F := rfl
  have hanti := happrox.antilipschitz hnum
  have heLip : ∃ C, LipschitzWith C e.symm := by
    refine ⟨(‖(I.symm : Plane →L[ℝ] Plane)‖₊⁻¹-1/2)⁻¹,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro x y
    have h := hanti.le_mul_dist (⟨e.symm x,mem_univ _⟩) (⟨e.symm y,mem_univ _⟩)
    change dist (e.symm x) (e.symm y) ≤ _ * dist (e (e.symm x)) (e (e.symm y)) at h
    simpa only [e.apply_symm_apply] using h
  have hunit (x : Plane) : IsUnit (fderiv ℝ F x) := by
    let A := fderiv ℝ F x
    have h := norm_fderiv_le_of_lipschitz ℝ hLip (x₀:=x)
    change ‖fderiv ℝ (fun y => F y-id y) x‖ ≤ _ at h
    rw [fderiv_fun_sub (hF.differentiable one_ne_zero x) differentiableAt_id, fderiv_id] at h
    have hsmall : ‖(1 : Plane →L[ℝ] Plane)-A‖<1 := by
      rw [norm_sub_rev]; exact h.trans_lt (by norm_num)
    simpa [A] using isUnit_one_sub_of_norm_lt_one hsmall
  let D (x : Plane) := ContinuousLinearEquiv.ofUnit (hunit x).unit
  have hDs (x : Plane) : HasFDerivAt e (D x : Plane →L[ℝ] Plane) x := by
    change HasFDerivAt F ((hunit x).unit : Plane →L[ℝ] Plane) x
    rw [(hunit x).unit_spec]
    exact (hF.differentiable one_ne_zero x).hasFDerivAt
  have hi := e.contDiff_symm hDs (show ContDiff ℝ 1 (e : Plane → Plane) from hF)
  have him : e '' univ = univ := by simp
  exact ⟨⟨e,heLip,univ,isOpen_univ,Eventually.of_forall (fun _ => mem_univ _),by simp [him],hF.contDiffOn,
    hi.contDiffOn⟩,he,rfl⟩

theorem eventual_deformation_add (V : Plane → Plane) (hV : ContDiff ℝ 1 V) (hK : HasCompactSupport V) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ T : Deformation, (T.map : Plane → Plane)=(fun x => x+t • V x) ∧ T.regular=univ := by
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hK hV one_ne_zero
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, ‖t‖*(C : ℝ) < 1/2 :=
    (show Continuous (fun t : ℝ => ‖t‖*(C : ℝ)) by fun_prop).continuousAt.eventually_lt_const (by norm_num)
  filter_upwards [hsmall] with t ht
  apply deformation_of_small_displacement (fun x => x+t • V x) (by fun_prop)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  simp only [add_sub_cancel_left,dist_smul₀]
  calc
    _ ≤ ‖t‖*((C : ℝ)*dist x y) := mul_le_mul_of_nonneg_left (hC.dist_le_mul x y) (norm_nonneg _)
    _ ≤ _ := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht.le) dist_nonneg

theorem eventual_deformation_smooth {F : ℝ × Plane → Plane} (hF : ContDiff ℝ ∞ F)
    {K : Set Plane} (hK : IsCompact K) (hfix : ∀ t x, x ∉ K → F (t,x)=x) (h0 : ∀ x, F (0,x)=x) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ T : Deformation, (T.map : Plane → Plane)=(fun x => F (t,x)) ∧ T.regular=univ := by
  let A := fun (t : ℝ) (x : Plane) => F (t,x)-x
  let D := fun z : ℝ × Plane => fderiv ℝ (A z.1) z.2
  have hA (t : ℝ) : ContDiff ℝ ∞ (A t) := (hF.comp (contDiff_prodMk_right t)).sub contDiff_id
  have hD : Continuous D := by
    have h (z : ℝ × Plane) : ContDiffAt ℝ ∞ D z := by
      apply ContDiffAt.fderiv (n:=∞) (m:=∞) (f:=fun p : ℝ × Plane => A p.1) (g:=Prod.snd) _ contDiffAt_snd (by simp)
      exact ((hF.contDiffAt.comp _ (contDiffAt_fst.fst.prodMk contDiffAt_snd)).sub contDiffAt_snd)
    exact continuous_iff_continuousAt.mpr (fun z => (h z).continuousAt)
  have hD0 (x : Plane) : D (0,x)=0 := by
    change fderiv ℝ (A 0) x=0
    rw [show A 0=(fun _ => 0) by funext y; simp [A,h0]]
    exact (hasFDerivAt_const (0:Plane) x).fderiv
  have hB : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ K, ‖D (t,x)‖<1/2 :=
    hK.eventually_forall_of_forall_eventually (fun x _ => hD.norm.continuousAt.eventually_lt_const (by change ‖D (0,x)‖<_; rw [hD0]; norm_num))
  filter_upwards [hB] with t ht
  apply deformation_of_small_displacement (fun x => F (t,x)) ((hF.comp (contDiff_prodMk_right t)).of_le (by simp))
  apply lipschitzWith_of_nnnorm_fderiv_le (hA t |>.differentiable (by simp))
  intro x
  by_cases hx : x∈K
  · exact_mod_cast (ht x hx).le
  · have he : A t =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp only [A,hfix t y hy,sub_self]
    change ‖fderiv ℝ (A t) x‖₊≤_
    rw [he.fderiv_eq,(hasFDerivAt_const (0:Plane) x).fderiv]; simp

theorem local_normal_outward {r : ℝ} (hr : r ∈ Icc rLo rHi) {u : Fin 3 → Plane} (hu : IsEquilateralFrame u)
    (s : Side) {η : Plane → ℝ} (hη : ContDiff ℝ 1 η) (hK : HasCompactSupport η)
    (hp : Function.support η ⊆ patch r u s) (hout : ∀ y ∈ sphere (sideCenter r u s) 1, 0≤η y) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ T : Deformation,
      (T.map : Plane → Plane)=radialMotion (sideCenter r u s) η t ∧ T.regular=univ ∧
      circularHexagon r u ⊆ T.map '' circularHexagon r u := by
  let c := sideCenter r u s
  let V := radialField c η
  have hs : ContDiff ℝ 1 V := hη.smul (contDiff_id.sub contDiff_const)
  have hk : HasCompactSupport V := hK.smul_right
  filter_upwards [(eventual_deformation_add V hs hk).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0)),
    self_mem_nhdsWithin] with t he ht
  obtain ⟨T,hT,hreg⟩ := he
  refine ⟨T,hT,hreg,?_⟩
  refine local_inclusion (U:=patch r u s) T.map ?_ (fun y hy => patch_disk hr hu s hy) ?_
  · intro x hx
    have h := Function.notMem_support.mp (mt (fun h => hp h) hx)
    change η x=0 at h
    rw [hT]; simp [V,radialField,h]
  · change closedBall c 1 ⊆ T.map '' closedBall c 1
    rw [hT]
    exact disk_subset_radialMotion_image c hη.continuous ht.le hout

end BlaschkeLebesgue.AmbientMotion

end

section

open Set Metric Filter MeasureTheory OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.HexagonCoefficients

open BlaschkeLebesgue.HexagonStressTensor BlaschkeLebesgue.AmbientMotion

open scoped Topology ContDiff

namespace BlaschkeLebesgue.AmbientCoefficients

structure SmoothMotion where
  map : ℝ × Plane → Plane
  smooth : ContDiff ℝ ∞ map
  compact : Set Plane
  isCompact : IsCompact compact
  fixed : ∀ t x, x∉compact → map (t,x)=x
  at_zero : ∀ x, map (0,x)=x

private theorem uniform_secant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : ℝ × Plane → E) {K : Set Plane} (hK : IsCompact K)
    (hs : ∀ x∈K, ContDiffAt ℝ ∞ G (0,x)) (hfix : ∀ t x, x∉K → G (t,x)=G (0,x)) :
    ∃ C : ℝ, 1≤C ∧ ∀ᶠ t : ℝ in 𝓝 0, ∀ x : Plane, ‖G (t,x)-G (0,x)‖ ≤ C*|t| := by
  have hb : ∃ B : ℝ, ∀ x∈K, ‖rate G (0,x)‖≤B := by
    apply hK.exists_bound_of_continuousOn
    intro x hx
    exact ((rate_smooth (hs x hx)).continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  obtain ⟨B,hB⟩ := hb
  let C := max 1 (B+1)
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ x∈K, DifferentiableAt ℝ G (t,x) ∧ ‖rate G (t,x)‖≤C := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    have hC : ‖rate G (0,x)‖<C := lt_of_lt_of_le (by linarith [hB x hx]) (le_max_right ..)
    have h1 : ContDiffAt ℝ 1 G (0,x) := (hs x hx).of_le (by simp)
    filter_upwards [h1.eventually (by simp), (rate_smooth (hs x hx)).continuousAt.norm.eventually_lt_const hC] with z hz hn
    exact ⟨hz.differentiableAt_one,hn.le⟩
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨C,le_max_left ..,?_⟩
  filter_upwards [ball_mem_nhds (0:ℝ) hε] with t ht
  intro x
  by_cases hx : x∈K
  · have hh (u : ℝ) (hu : u∈ball 0 ε) : HasDerivAt (fun v => G (v,x)) (rate G (u,x)) u :=
      (he hu x hx).1.hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const ..))
    simpa using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (hh u hu).hasDerivWithinAt) (fun u hu => (he hu x hx).2)
      (convex_ball (0:ℝ) ε) (mem_ball_self hε) ht
  · rw [hfix t x hx,sub_self,norm_zero]
    exact mul_nonneg ((zero_le_one' ℝ).trans (le_max_left ..)) (abs_nonneg _)

namespace SmoothMotion

noncomputable def spatial (F : SmoothMotion) (z : ℝ × Plane) : Plane →L[ℝ] Plane :=
  fderiv ℝ (fun y => F.map (z.1,y)) z.2

noncomputable def backward (F : SmoothMotion) (z : ℝ × Plane) : Plane →L[ℝ] Plane :=
  (F.spatial z).inverse

noncomputable def jacobian (F : SmoothMotion) (z : ℝ × Plane) : ℝ := |(F.spatial z).det|

noncomputable def inverseJacobian (F : SmoothMotion) (z : ℝ × Plane) : ℝ := |(F.backward z).det|

noncomputable def initialVelocity (F : SmoothMotion) (x : Plane) := rate F.map (0,x)

theorem spatial_zero (F : SmoothMotion) (x : Plane) : F.spatial (0,x)=ContinuousLinearMap.id ℝ Plane := by
  change fderiv ℝ (fun y => F.map (0,y)) x = _
  rw [show (fun y => F.map (0,y))=id from funext F.at_zero,fderiv_id]

theorem spatial_off (F : SmoothMotion) (t : ℝ) {x : Plane} (hx : x∉F.compact) :
    F.spatial (t,x)=ContinuousLinearMap.id ℝ Plane := by
  have h : (fun y => F.map (t,y))=ᶠ[𝓝 x] id := mem_of_superset (F.isCompact.isClosed.isOpen_compl.mem_nhds hx) fun y hy => F.fixed t y hy
  exact h.fderiv_eq.trans fderiv_id

theorem spatial_smooth (F : SmoothMotion) : ContDiff ℝ ∞ F.spatial := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  apply ContDiffAt.fderiv (n:=∞) (m:=∞) (f:=fun p : ℝ × Plane => fun y => F.map (p.1,y)) (g:=Prod.snd) _ contDiffAt_snd (by simp)
  exact F.smooth.contDiffAt.comp _ (contDiffAt_fst.fst.prodMk contDiffAt_snd)

theorem backward_zero (F : SmoothMotion) (x : Plane) : F.backward (0,x)=ContinuousLinearMap.id ℝ Plane := by
  rw [backward,F.spatial_zero]
  exact ContinuousLinearMap.inverse_equiv (ContinuousLinearEquiv.refl ℝ Plane)

theorem backward_smooth (F : SmoothMotion) (x : Plane) : ContDiffAt ℝ ∞ F.backward (0,x) := by
  have h : (F.spatial (0,x)).IsInvertible := by rw [F.spatial_zero]; exact ContinuousLinearMap.isInvertible_equiv (f:=ContinuousLinearEquiv.refl ℝ Plane)
  exact h.contDiffAt_map_inverse.comp _ F.spatial_smooth.contDiffAt

theorem exists_deformation (F : SmoothMotion) : ∀ᶠ t : ℝ in 𝓝 0, ∃ T : Deformation,
    (T.map : Plane → Plane)=(fun x => F.map (t,x)) ∧ T.regular=univ :=
  eventual_deformation_smooth F.smooth F.isCompact F.fixed F.at_zero

theorem realized_inverse (F : SmoothMotion) {t : ℝ} {T : Deformation} (he : (T.map : Plane → Plane)=(fun x => F.map (t,x)))
    (hreg : T.regular=univ) (x : Plane) : T.inverseSpatial x = F.backward (t,x) := by
  have hx : x∈T.regular := hreg ▸ mem_univ _
  have hy := mem_image_of_mem T.map hx
  have hF := ((T.smoothOn x hx).contDiffAt (T.isOpen_regular.mem_nhds hx)).differentiableAt_one
  have hB := ((T.inverseSmoothOn _ hy).contDiffAt ((T.map.isOpenMap _ T.isOpen_regular).mem_nhds hy)).differentiableAt_one
  have hf' : HasFDerivAt T.map (fderiv ℝ T.map x) (T.map.symm (T.map x)) := by simpa only [T.map.symm_apply_apply] using hF.hasFDerivAt
  have h := (hf'.comp (T.map x) hB.hasFDerivAt).fderiv
  rw [show T.map ∘ T.map.symm=id from funext T.map.apply_symm_apply,fderiv_id] at h
  change T.inverseSpatial x = (fderiv ℝ (fun y => F.map (t,y)) x).inverse
  rw [←he]
  exact (ContinuousLinearMap.inverse_eq h.symm (inverse_comp T hx)).symm

theorem first_rates (F : SmoothMotion) (x : Plane) :
    let D := fderiv ℝ F.initialVelocity x
    HasDerivAt (fun t => F.spatial (t,x)) D 0 ∧
    HasDerivAt (fun t => F.jacobian (t,x)) (LinearMap.trace ℝ Plane D.toLinearMap) 0 ∧
    HasDerivAt (fun t => F.backward (t,x)) (-D) 0 := by
  have hF := mixed_shape_derivative (F.smooth.contDiffAt (x:=(0,x)))
    (Eventually.of_forall fun t : ℝ => F.smooth.differentiable (by simp) (t,x))
  have hB := time_derivative (F.backward_smooth x)
  have hInv : ∀ᶠ t : ℝ in 𝓝 0, (F.backward (t,x)).comp (F.spatial (t,x))=ContinuousLinearMap.id ℝ Plane := by
    filter_upwards [F.exists_deformation] with t ht
    obtain ⟨T,he,hreg⟩ := ht
    rw [←F.realized_inverse he hreg x]
    change (T.inverseSpatial x).comp (fderiv ℝ (fun y => F.map (t,y)) x)=_
    rw [←he]; exact inverse_comp T (hreg ▸ mem_univ _)
  exact ⟨hF,hasDerivAt_abs_det hF (F.spatial_zero x), hasDerivAt_inverse hF hB (F.spatial_zero x) (F.backward_zero x) hInv ▸ hB⟩

theorem uniform_coefficients (F : SmoothMotion) : ∃ C : ℝ, 1≤C ∧
    ∀ᶠ t : ℝ in 𝓝 0, ∀ x : Plane,
      ‖F.map (t,x)-x‖≤C*|t| ∧ ‖F.spatial (t,x)-ContinuousLinearMap.id ℝ Plane‖≤C*|t| ∧
      ‖F.backward (t,x)-ContinuousLinearMap.id ℝ Plane‖≤C*|t| ∧
      |F.jacobian (t,x)-1|≤C*|t| ∧ |F.inverseJacobian (t,x)-1|≤C*|t| := by
  let G := fun z => (F.map z,F.spatial z,F.backward z,F.jacobian z,F.inverseJacobian z)
  have hId : (ContinuousLinearMap.id ℝ Plane).det=1 := by simp [ContinuousLinearMap.det]
  have hG (x : Plane) : ContDiffAt ℝ ∞ G (0,x) := by
    have hJ := (smooth_det.contDiffAt.comp _ F.spatial_smooth.contDiffAt).abs
      (show (F.spatial (0,x)).det≠0 by rw [F.spatial_zero,hId]; norm_num)
    have hI := (smooth_det.contDiffAt.comp _ (F.backward_smooth x)).abs
      (show (F.backward (0,x)).det≠0 by rw [F.backward_zero,hId]; norm_num)
    exact F.smooth.contDiffAt.prodMk (F.spatial_smooth.contDiffAt.prodMk ((F.backward_smooth x).prodMk (hJ.prodMk hI)))
  have hGf (t : ℝ) (x : Plane) (hx : x∉F.compact) : G (t,x)=G (0,x) := by
    simp only [G,jacobian,inverseJacobian,backward,F.fixed t x hx,F.at_zero,F.spatial_off t hx,F.spatial_zero]
  obtain ⟨C,hC,h⟩ := uniform_secant G F.isCompact (fun x _ => hG x) hGf
  refine ⟨C,hC,h.mono fun t ht x => ?_⟩
  have hz (x : Plane) : F.jacobian (0,x)=1 := by rw [jacobian,F.spatial_zero,hId,abs_one]
  have hi (x : Plane) : F.inverseJacobian (0,x)=1 := by rw [inverseJacobian,F.backward_zero,hId,abs_one]
  simpa only [G,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,F.at_zero,F.spatial_zero,F.backward_zero,hz,hi,
    max_le_iff,Real.norm_eq_abs] using ht x

theorem realized_uniform (F : SmoothMotion) : ∃ C : ℝ, 1≤C ∧ ∀ᶠ t : ℝ in 𝓝 0,
    ∀ T : Deformation, (T.map : Plane → Plane)=(fun x => F.map (t,x)) → T.regular=univ → ∀ x : Plane,
      ‖T.map x-x‖≤C*|t| ∧ ‖T.map.symm x-x‖≤C*|t| ∧
      ‖fderiv ℝ T.map x-ContinuousLinearMap.id ℝ Plane‖≤C*|t| ∧
      ‖fderiv ℝ T.map.symm x-ContinuousLinearMap.id ℝ Plane‖≤C*|t| ∧
      ‖T.inverseSpatial x-ContinuousLinearMap.id ℝ Plane‖≤C*|t| ∧
      |T.jac x-1|≤C*|t| ∧ abs (|(fderiv ℝ T.map.symm x).det|-1)≤C*|t| := by
  obtain ⟨C,hC,h⟩ := F.uniform_coefficients
  refine ⟨C,hC,h.mono fun t ht T hT hreg x => ?_⟩
  have h₁ := ht x
  have h₂ := ht (T.map.symm x)
  have hi (y : Plane) : T.inverseSpatial y=F.backward (t,y) := F.realized_inverse hT hreg y
  have hib : fderiv ℝ T.map.symm x = F.backward (t,T.map.symm x) := by
    have hy := hi (T.map.symm x)
    simpa only [Deformation.inverseSpatial,T.map.apply_symm_apply] using hy
  have hxy : F.map (t,T.map.symm x)=x := (congrFun hT _).symm.trans (T.map.apply_symm_apply x)
  refine ⟨(congrFun hT x) ▸ h₁.1,?_,?_,hib ▸ h₂.2.2.1,(hi x) ▸ h₁.2.2.1,?_,?_⟩
  · have hm := h₂.1
    rw [hxy,norm_sub_rev] at hm
    exact hm
  · rw [hT]; exact h₁.2.1
  · rw [Deformation.jac,hT]; exact h₁.2.2.2.1
  · rw [hib]; exact h₂.2.2.2.2

theorem realized_rates (F : SmoothMotion) (t : ℕ → ℝ) (ht : ∀ i, 0<t i)
    (ht0 : Tendsto t atTop (𝓝 0)) (T : ℕ → Deformation)
    (hT : ∀ i, ((T i).map : Plane → Plane)=fun x => F.map (t i,x))
    (hreg : ∀ i, (T i).regular=univ) (x : Plane) :
    let D := fderiv ℝ F.initialVelocity x
    Tendsto (fun i => (t i)⁻¹ • ((T i).inverseSpatial x-ContinuousLinearMap.id ℝ Plane)) atTop (𝓝 (-D)) ∧
    Tendsto (fun i => ((T i).jac x-1)/t i) atTop (𝓝 (LinearMap.trace ℝ Plane D.toLinearMap)) := by
  have hne : Tendsto t atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨ht0,Eventually.of_forall fun i => (ht i).ne'⟩
  have hb (i : ℕ) : (T i).inverseSpatial x=F.backward (t i,x) := F.realized_inverse (hT i) (hreg i) x
  have hj (i : ℕ) : (T i).jac x=F.jacobian (t i,x) := by rw [Deformation.jac,hT]; rfl
  have hj0 : F.jacobian (0,x)=1 := by simp [jacobian,F.spatial_zero,ContinuousLinearMap.det]
  simp only [hb,hj]
  constructor
  · simpa only [Function.comp_def,slope_def_module,sub_zero,F.backward_zero] using (F.first_rates x).2.2.tendsto_slope.comp hne
  · simpa only [Function.comp_def,slope_def_field,sub_zero,hj0] using (F.first_rates x).2.1.tendsto_slope.comp hne

end SmoothMotion

end BlaschkeLebesgue.AmbientCoefficients

end

section

open Set Filter MeasureTheory Function

open scoped Topology RealInnerProductSpace ContDiff

open OMA.S_arxiv_2011_07244 BlaschkeLebesgue.MixedBoundaryTests BlaschkeLebesgue.Caps

open BlaschkeLebesgue.AmbientCoefficients BlaschkeLebesgue.HexagonCoefficients

namespace BlaschkeLebesgue.ShapeVariation

theorem signed_energy_rigid (e : Plane ≃ᵃⁱ[ℝ] Plane) (p lam : ℝ) (u : Plane → ℝ) (G : Plane → Plane →L[ℝ] ℝ) :
    signedEnergy p lam (u ∘ e) (reflectedG e G) = signedEnergy p lam u G := by
  have h (f : Plane → ℝ) : (∫ x, f (e x))=∫ x, f x :=
    (rigid_measurePreserving e).integral_comp e.toHomeomorph.measurableEmbedding f
  simp only [signedEnergy,reflectedG,ContinuousLinearMap.opNorm_comp_linearIsometryEquiv,comp_apply]
  rw [h (fun x => ‖G x‖^p),h (fun x => |u x|^p)]

theorem rigid_riesz (L : Plane ≃ₗᵢ[ℝ] Plane) (g : Plane →L[ℝ] ℝ) :
    L ((InnerProductSpace.toDual ℝ Plane).symm (g.comp L.toContinuousLinearEquiv.toContinuousLinearMap)) =
      (InnerProductSpace.toDual ℝ Plane).symm g := by
  apply ext_inner_right ℝ
  intro y
  obtain ⟨z,rfl⟩ := L.surjective y
  rw [L.inner_map_map,InnerProductSpace.toDual_symm_apply,InnerProductSpace.toDual_symm_apply]
  rfl

theorem rigid_stress (e : Plane ≃ᵃⁱ[ℝ] Plane) (p lam : ℝ) (u : Plane → ℝ) (G : Plane → Plane →L[ℝ] ℝ)
    (d b : Plane → Plane →L[ℝ] Plane)
    (hc : ∀ x y, e.linearIsometryEquiv (b x y)=d (e x) (e.linearIsometryEquiv y)) :
    stressWork p lam (u ∘ e) (reflectedG e G) b = stressWork p lam u G d := by
  let L := e.linearIsometryEquiv
  have htr (x : Plane) : LinearMap.trace ℝ Plane (b x).toLinearMap = LinearMap.trace ℝ Plane (d (e x)).toLinearMap := by
    have he : L.toLinearEquiv.conj (b x).toLinearMap = (d (e x)).toLinearMap := by
      apply LinearMap.ext
      intro y
      obtain ⟨z,rfl⟩ := L.surjective y
      change L (b x (L.symm (L z)))=d (e x) (L z)
      rw [L.symm_apply_apply]; exact hc x z
    rw [←he,LinearMap.trace_conj']
  have hn (x : Plane) : ‖reflectedG e G x‖=‖G (e x)‖ := ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ L
  have hv (x : Plane) : (reflectedG e G x) (b x ((InnerProductSpace.toDual ℝ Plane).symm (reflectedG e G x))) =
      (G (e x)) (d (e x) ((InnerProductSpace.toDual ℝ Plane).symm (G (e x)))) := by
    change G (e x) (L (b x _))=_
    rw [hc]
    exact congrArg (fun q => G (e x) (d (e x) q)) (rigid_riesz L (G (e x)))
  have h (f : Plane → ℝ) : (∫ x, f (e x))=∫ x, f x :=
    (rigid_measurePreserving e).integral_comp e.toHomeomorph.measurableEmbedding f
  simp only [stressWork,htr,hn,hv,comp_apply]
  rw [h (fun x => LinearMap.trace ℝ Plane (d x).toLinearMap*‖G x‖^p-p*‖G x‖^(p-2)*(G x (d x ((InnerProductSpace.toDual ℝ Plane).symm (G x))))),
    h (fun x => LinearMap.trace ℝ Plane (d x).toLinearMap*|u x|^p)]

theorem motion_velocity_smooth (F : SmoothMotion) : ContDiff ℝ ∞ F.initialVelocity :=
  contDiff_iff_contDiffAt.mpr fun x => (rate_smooth (F.smooth.contDiffAt (x := (0,x)))).comp x (contDiffAt_const.prodMk contDiffAt_id)

theorem conjugate_stress (B A : SmoothMotion) (e : Plane ≃ᵃⁱ[ℝ] Plane)
    (hconj : ∀ t x, e (B.map (t,x))=A.map (t,e x))
    (p lam : ℝ) (u : Plane → ℝ) (G : Plane → Plane →L[ℝ] ℝ) :
    stressWork p lam (u ∘ e) (reflectedG e G) (fderiv ℝ B.initialVelocity) =
      stressWork p lam u G (fderiv ℝ A.initialVelocity) := by
  apply rigid_stress
  let L := e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  have hd (x : Plane) : HasFDerivAt (e : Plane → Plane) L x := e.toAffineIsometry.toContinuousAffineMap.hasFDerivAt
  have hv (x : Plane) : L (B.initialVelocity x)=A.initialVelocity (e x) := by
    have h := (hd _).comp_hasDerivAt 0 (time_derivative (B.smooth.contDiffAt (x := (0,x))))
    have ha := time_derivative (A.smooth.contDiffAt (x := (0,e x)))
    exact (h.congr_of_eventuallyEq (.of_forall fun t => (hconj t x).symm)).unique ha
  intro x y
  have h1 := L.hasFDerivAt.comp x ((motion_velocity_smooth B).differentiable (by simp) x).hasFDerivAt
  have h2 := ((motion_velocity_smooth A).differentiable (by simp) (e x)).hasFDerivAt.comp x (hd x)
  have he := (h1.congr_of_eventuallyEq (.of_forall fun z => (hv z).symm)).unique h2
  exact DFunLike.congr_fun he y

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Filter Function MeasureTheory Topology

open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.Polarization

namespace BlaschkeLebesgue.MixedBoundaryTests

private theorem Strong.congr {V : Type} [NormedAddCommGroup V] {p : ℝ} {f g : ℕ→Plane→V} {v w : Plane→V}
    (h : Strong p f v) (he : ∀ i, f i =ᵐ[volume] g i) (h0 : v =ᵐ[volume] w) : Strong p g w := by
  refine ⟨fun i => (memLp_congr_ae (he i)).mp (h.seq_mem i),(memLp_congr_ae h0).mp h.mem,h.lim.congr fun i => ?_⟩
  rw [←toReal_eLpNorm ((h.seq_mem i).sub h.mem).1,
    ←toReal_eLpNorm (((memLp_congr_ae (he i)).mp (h.seq_mem i)).sub ((memLp_congr_ae h0).mp h.mem)).1,eLpNorm_congr_ae ((he i).sub h0)]

private theorem Strong.piece {V : Type} [NormedAddCommGroup V] {p : ℝ} (hp : 1≤p) {f g : ℕ→Plane→V}
    {v w : Plane→V} (h : Strong p f v) (k : Strong p g w) {S : Set Plane} [DecidablePred (·∈S)] (hS : MeasurableSet S) :
    Strong p (fun i x => if x∈S then f i x else g i x) (fun x => if x∈S then v x else w x) := by
  classical
  apply ((h.indicator hS).add (k.indicator hS.compl) hp).congr
  · intro i
    filter_upwards with x
    by_cases hx : x∈S <;> simp [hx]
  · filter_upwards with x
    by_cases hx : x∈S <;> simp [hx]

private theorem Strong.fixed_scalar {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ}
    {f : ℕ→Plane→V} {v : Plane→V} (h : Strong p f v) (hp : 1≤p) {a : Plane→ℝ}
    (ha : Continuous a) {C : ℝ} (hC : ∀ x, ‖a x‖≤C) :
    Strong p (fun i => a • f i) (a • v) :=
  h.weight hp (fun _ => ha.aestronglyMeasurable) ha.aestronglyMeasurable
    ((norm_nonneg _).trans (hC 0)) (fun _ => hC) hC (.of_forall fun _ => tendsto_const_nhds)

private theorem Strong.smul_fixed {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ}
    {f : ℕ→Plane→ℝ} {v : Plane→ℝ} (h : Strong p f v) {A : Plane→V}
    (ha : Continuous A) {C : ℝ} (hC : ∀ x, ‖A x‖≤C) :
    Strong p (fun i => f i • A) (v • A) :=
  h.field (fun x t => t • A x) ((norm_nonneg _).trans (hC 0)) (by simp) (fun x a b => by
      rw [←sub_smul,norm_smul,mul_comm C]; exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _))
    (fun _ hg => hg.smul ha.aestronglyMeasurable)

private theorem strong_data {K : Set Plane} (hK : IsCompact K) {p : ℝ} {u : Plane→ℝ}
    {G : Plane→Plane→L[ℝ]ℝ} (hz : ZeroTraceTrial K p u G) :
    ∃ f : ℕ→Plane→ℝ, (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i) ∧ tsupport (f i) ⊆ interior K) ∧
      Strong p f u ∧ Strong p (fun i => fderiv ℝ (f i)) G := by
  obtain ⟨hm,hg,f,hf,hu,hG⟩ := hz
  have hc i : HasCompactSupport (f i) := hK.of_isClosed_subset (isClosed_tsupport _) ((hf i).2.trans interior_subset)
  exact ⟨f,fun i => ⟨(hf i).1,hc i,(hf i).2⟩,
    ⟨fun i => (hf i).1.continuous.memLp_of_hasCompactSupport (hc i),hm,hu⟩,
    ⟨fun i => ((hf i).1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport ((hc i).fderiv ℝ),hg,hG⟩⟩

namespace Cell

variable {K : Set Plane} (D : Cell K)

theorem weak_signed_test (hK : IsCompact K) {p : ℝ} (hp : 1≤p) {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ}
    (hz : ZeroTraceTrial K p u G) {J : ℝ×ℝ→ℝ} (hJ : ContDiff ℝ ∞ J) (hcJ : HasCompactSupport J)
    {δ : ℝ} (hδ : 0<δ) (hflat : ∀ a b, |b-a|≤δ → J (a,b)=0) {χ : ℝ→ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ0 : ∀ t≤0, χ t=0) (hb : ∃ C : ℝ, ∀ x, ‖χ (D.X 0 x)‖≤C)
    (hd : ∃ C : ℝ, ∀ x, ‖fderiv ℝ (χ ∘ D.X 0) x‖≤C) :
    let w := χ ∘ D.X 0
    ZeroTraceTrial K p (fun x => w x*D.halfTest 0 J u x)
      (fun x => w x • D.testGradient 0 J u G x+D.halfTest 0 J u x • fderiv ℝ w x) := by
  let w := χ ∘ D.X 0
  have hw : ContDiff ℝ ∞ w := hχ.comp (D.smooth_X 0)
  obtain ⟨f,hf,h,hg⟩ := strong_data hK hz
  obtain ⟨σ,_,hv,hG⟩ := D.halfTest_strong 0 hp h (fun i => (hf i).1) hg hJ hcJ hδ hflat
  obtain ⟨B,hB⟩ := hb
  obtain ⟨C,hC⟩ := hd
  let t (i : ℕ) := D.halfTest 0 J (f (σ i))
  have hs i := D.signed_test hJ hδ hflat (hf (σ i)).1 (hf _).2.1 (hf _).2.2 hχ hχ0
  have ht i : ContDiff ℝ ∞ (t i) := D.halfTest_smooth _ hJ hδ hflat (hf _).1
  have h1 := hv.fixed_scalar hp hw.continuous hB
  have h2 := (hG.fixed_scalar hp hw.continuous hB).add
    (hv.smul_fixed (hw.continuous_fderiv (by simp)) hC) hp
  have der (i) : fderiv ℝ (fun x => w x*t i x) = w • fderiv ℝ (t i)+t i • fderiv ℝ w := by
    funext x
    exact ((hw.differentiable (by simp) x).hasFDerivAt.mul ((ht i).differentiable (by simp) x).hasFDerivAt).fderiv
  refine ⟨h1.mem,h2.mem,fun i x => w x*t i x,fun i => hs i,h1.lim,?_⟩
  simp only [der]
  exact h2.lim

theorem weak_even_test (hK : IsCompact K) {p : ℝ} (hp : 1≤p) {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ}
    (hz : ZeroTraceTrial K p u G) {J : ℝ×ℝ→ℝ} (hJ : ContDiff ℝ ∞ J) (hcJ : HasCompactSupport J)
    {δ : ℝ} (hδ : 0<δ) (hflat : ∀ a b, |b-a|≤δ → J (a,b)=0)
    {n : Plane} (hn : ‖n‖=1) (hsym : MapsTo (mirror n 0) K K) (hside : ∀ x, 0≤⟪n,x⟫ → 0≤D.X 1 x) :
    let H := D.testGradient 1 J u G
    ZeroTraceTrial K p (D.halfTest 1 J u ∘ evenFold n)
      (fun x => if ⟪n,x⟫<0 then reflectedG (mirror n 0) H x else H x) := by
  classical
  let E := mirror n 0
  let S := {x : Plane | ⟪n,x⟫<0}
  have hS : MeasurableSet S := (mirror_halves hn 0).1
  obtain ⟨f,hf,h,hg⟩ := strong_data hK hz
  obtain ⟨σ,_,hv,hG⟩ := D.halfTest_strong 1 hp h (fun i => (hf i).1) hg hJ hcJ hδ hflat
  let t (i : ℕ) := D.halfTest 1 J (f (σ i))
  have hs i := D.even_test hJ hδ hflat (hf (σ i)).1 (hf _).2.1 (hf _).2.2 hn hsym hside (zero_lt_one.trans_le hp)
  have eqn (a : Plane→ℝ) (x : Plane) : (if x∈S then (a ∘ E) x else a x) = (a ∘ evenFold n) x := by
    by_cases hx : x∈S
    · exact (if_pos hx).trans (by simp only [comp_apply,evenFold_neg hn (le_of_lt hx),E])
    · exact (if_neg hx).trans (by simp only [comp_apply,evenFold_pos (le_of_not_gt hx)])
  have h1 := ((hv.rigid E).piece hp hv hS).congr (fun _ => .of_forall (eqn _)) (.of_forall (eqn _))
  have h2 := (strong_reflectedG (e := E) hG).piece hp hG hS
  have eqD i : (fun x => if x∈S then reflectedG E (fderiv ℝ (t i)) x else fderiv ℝ (t i) x) =ᵐ[volume]
      fderiv ℝ (t i ∘ evenFold n) := (even_gradient hn ((D.halfTest_smooth 1 hJ hδ hflat (hf (σ i)).1).differentiable (by simp))).mono (fun _ h => h.symm)
  have h2' := h2.congr eqD Filter.EventuallyEq.rfl
  exact zeroTrace_of_limit hK hp (fun i => hs i) h1.mem h2'.mem h1.lim h2'.lim

end Cell

end BlaschkeLebesgue.MixedBoundaryTests

end

section

open Set Filter Function MeasureTheory Topology Metric

open scoped RealInnerProductSpace NNReal ENNReal

open OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.Caps BlaschkeLebesgue.H2Endpoints BlaschkeLebesgue.CircularHexagons

open BlaschkeLebesgue.CircularSectors BlaschkeLebesgue.CircleReflection

open BlaschkeLebesgue.ComparisonCells BlaschkeLebesgue.Polarization

namespace BlaschkeLebesgue.MixedBoundaryTests

noncomputable def swapNormal (u : Fin 3→Plane) (j k : Fin 3) : Plane := (Real.sqrt 3)⁻¹ • (u j-u k)

theorem swapNormal_unit {u : Fin 3→Plane} (hu : IsEquilateralFrame u) {j k : Fin 3} (hjk : j≠k) :
    ‖swapNormal u j k‖=1 := by
  rw [swapNormal,norm_smul_of_nonneg (by positivity),←dist_eq_norm,hu.2 _ _ hjk,inv_mul_cancel₀ (by positivity)]

theorem swapNormal_symmetry {u : Fin 3→Plane} (hu : IsEquilateralFrame u) (r : ℝ) (j k : Fin 3) :
    MapsTo (mirror (swapNormal u j k) 0) (circularHexagon r u) (circularHexagon r u) := by
  let L := (ℝ ∙ (u j-u k))ᗮ.reflection
  have hE (x : Plane) : mirror (swapNormal u j k) 0 x=L x := by
    simp only [mirror,swapNormal,Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr
      (inv_ne_zero (by positivity : Real.sqrt 3≠0)))]
    change L x+(2*(0:ℝ)) • _=L x
    simp
  have hA : L (u j)=u k := Submodule.reflection_sub (by rw [hu.1,hu.1])
  have hB : L (u k)=u j := by rw [←hA]; exact Submodule.reflection_reflection _ _
  have hperm (i : Fin 3) : L (u i)=u (Equiv.swap j k i) := by
    by_cases hi : i=j
    · simpa [hi] using hA
    by_cases hi' : i=k
    · simpa [hi'] using hB
    rw [Equiv.swap_apply_of_ne_of_ne hi hi']
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left,inner_sub_right,frame_inner hu hi,frame_inner hu hi',sub_self]
  rintro x ⟨i,l,hil,hx⟩
  rw [hE]
  refine ⟨Equiv.swap j k i,Equiv.swap j k l,(Equiv.swap j k).injective.ne hil,?_⟩
  have h := mem_image_of_mem L hx
  rwa [image_radialFan,map_smul,map_smul,hperm,hperm] at h

theorem actual_cell_normals {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r≤1/2)
    {u : Fin 3→Plane} (hu : IsEquilateralFrame u) (i : Side) :
    let D := actualCell hlo hhi hu i
    ∃ n m : Plane, ‖n‖=1 ∧ ‖m‖=1 ∧
      MapsTo (mirror n 0) (circularHexagon r u) (circularHexagon r u) ∧
      MapsTo (mirror m 0) (circularHexagon r u) (circularHexagon r u) ∧
      (∀ x, 0≤⟪n,x⟫ ↔ 0≤D.X 1 x) ∧ (∀ x, 0<⟪n,x⟫ ↔ 0<D.X 1 x) ∧
      (∀ x∈chordCone D.q D.a D.b ∩ ball D.c 1, 0≤⟪n,x⟫ ∧ 0≤⟪m,x⟫) ∧
      ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧
        (InnerProductSpace.toDual ℝ Plane).symm (coeff D.independent 0) = s • n+t • m := by
  let D := actualCell hlo hhi hu i
  let j := i.val.1
  let l := i.val.2
  have hjl : j≠l := i.property
  obtain ⟨k,hjk,hlk⟩ : ∃ k : Fin 3, j≠k ∧ l≠k := by
    exact (by decide : ∀ j l : Fin 3, ∃ k : Fin 3, j≠k ∧ l≠k) j l
  let n := swapNormal u k l
  let m := swapNormal u j k
  let e := u j
  let f := -u l
  let R := 1-r
  let ξ := (1-2*r)/(2-3*r)
  let T := (3/2:ℝ)/(Real.sqrt 3)
  have hT : 0<T := by dsimp [T]; positivity
  have hr := minRadius_pos.trans_le hlo
  have hR : 0<R := by dsimp [R]; linarith
  have hden : 0<2-3*r := by linarith
  have hξ : 0≤ξ := div_nonneg (by linarith) hden.le
  have hξR : ξ<R := by dsimp [ξ,R]; rw [div_lt_iff₀ hden]; nlinarith [sq_nonneg (r-1/2)]
  have he : ‖e‖=1 := hu.1 _
  have hf : ‖f‖=1 := by simp [f,hu.1]
  have hne : ⟪n,e⟫=0 := by simp only [n,e,swapNormal,real_inner_smul_left,inner_sub_left,
    frame_inner hu hjk.symm,frame_inner hu hjl.symm,sub_self,mul_zero]
  have hnf : ⟪n,f⟫=T := by
    simp only [n,f,swapNormal,real_inner_smul_left,inner_neg_right,inner_sub_left,
      frame_inner hu hlk.symm,real_inner_self_eq_norm_sq,hu.1,T]; ring
  have hme : ⟪m,e⟫=T := by
    simp only [m,e,swapNormal,real_inner_smul_left,inner_sub_left,real_inner_self_eq_norm_sq,
      hu.1,frame_inner hu hjk.symm,T]; ring
  have hmf : ⟪m,f⟫=0 := by simp only [m,f,swapNormal,real_inner_smul_left,inner_neg_right,
    inner_sub_left,frame_inner hu hjl,frame_inner hu hlk.symm,sub_self,neg_zero,mul_zero]
  have hq : D.q=ξ • e := rfl
  have hA : D.a-D.q=(R-ξ) • e := (sub_smul _ _ _).symm
  have hB : D.b-D.q=r • f-ξ • e := by simp [D,actualCell,ξ,e,f,j,l,axisPoint]
  have hnx (x : Plane) : ⟪n,x⟫ = (D.X 1 x)*(r*T) := by
    have hx := congrArg (fun z => ⟪n,z⟫) (coord_expansion D.independent x)
    change ⟪n,x-D.q⟫=⟪n,D.X 0 x • (D.a-D.q)+D.X 1 x • (D.b-D.q)⟫ at hx
    rw [hA,hB] at hx
    simpa only [hq,inner_sub_right,inner_add_right,real_inner_smul_right,hne,hnf,mul_zero,
      sub_zero,zero_add] using hx
  refine ⟨n,m,swapNormal_unit hu hlk.symm,swapNormal_unit hu hjk,swapNormal_symmetry hu _ _ _,
    swapNormal_symmetry hu _ _ _,fun x => by rw [hnx,mul_nonneg_iff_of_pos_right (mul_pos hr hT)],
    fun x => by rw [hnx,mul_pos_iff_of_pos_right (mul_pos hr hT)],?_,?_⟩
  · intro x hx
    obtain ⟨s,t,hs,ht,h⟩ := chordCone_wedge hlo hhi hu i hx
    have heq : x=s • (R • e)+t • (r • f) := by simpa only [R,e,f,j,l,smul_neg,neg_smul] using h
    rw [heq]
    simp only [inner_add_right,real_inner_smul_right,hne,hnf,hme,hmf,mul_zero,zero_add,add_zero]
    exact ⟨by positivity,by positivity⟩
  · let B := (R-ξ)*r*T
    have hBpos : 0<B := mul_pos (mul_pos (sub_pos.mpr hξR) hr) hT
    refine ⟨ξ/B,r/B,div_nonneg hξ hBpos.le,div_nonneg hr.le hBpos.le,?_⟩
    apply (InnerProductSpace.toDual ℝ Plane).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext x
    have hv := coord_vector D.independent
    let v0 := coeff D.independent 0 x
    let v1 := coeff D.independent 1 x
    have hex : x=v0 • (D.a-D.q)+v1 • (D.b-D.q) := by
      simpa only [add_sub_cancel_right] using coord_expansion D.independent (x+D.q)
    rw [hex,map_add,map_smul,map_smul,hv.1,hv.2.1,smul_eq_mul,smul_eq_mul,mul_one,mul_zero,add_zero]
    change v0=⟪(ξ/B) • n+(r/B) • m,v0 • (D.a-D.q)+v1 • (D.b-D.q)⟫
    rw [hA,hB]
    simp only [inner_add_left,inner_add_right,inner_sub_right,real_inner_smul_left,real_inner_smul_right,hne,hnf,hme,hmf,
      mul_zero,sub_zero,zero_add,zero_sub]
    field_simp [B,(sub_pos.mpr hξR).ne',hr.ne',hT.ne']
    ring

end BlaschkeLebesgue.MixedBoundaryTests

end

section

open Set Filter Function Metric MeasureTheory Topology

open scoped RealInnerProductSpace ENNReal

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.Polarization

namespace BlaschkeLebesgue.DirectionalOrder

theorem ordered_translates {u : Plane → ℝ} (hu : Measurable u) {n : Plane} (hn : ‖n‖ = 1)
    (hord : ∀ s : ℝ, 0 < s → ∀ᵐ x, ⟪n,x⟫ < s → u (mirror n s x) ≤ u x) :
    ∀ᵐ h : ℝ, 0 < h → ∀ᵐ x : Plane, 0 < ⟪n,x⟫ → u (x+(2*h) • n) ≤ u x := by
  let Q (s : ℝ) (x : Plane) := 0 < s → ⟪n,x⟫ < s → u (x+(2*(s-⟪n,x⟫)) • n) ≤ u x
  have hQ (s : ℝ) : ∀ᵐ x, Q s x := by
    by_cases hs : 0 < s
    · filter_upwards [hord s hs] with x hx
      intro _ h
      simpa only [mirror_apply hn] using hx h
    · exact ae_of_all _ fun _ h => (hs h).elim
  have hmeas : MeasurableSet {z : ℝ × Plane | Q z.1 z.2} := by
    dsimp [Q]
    measurability
  have hx : ∀ᵐ x : Plane, ∀ᵐ s : ℝ, Q s x :=
    (Measure.ae_ae_comm hmeas).1 (ae_of_all _ hQ)
  let P (x : Plane) (h : ℝ) := 0 < h → 0 < ⟪n,x⟫ → u (x+(2*h) • n) ≤ u x
  have hP : ∀ᵐ x : Plane, ∀ᵐ h : ℝ, P x h := by
    filter_upwards [hx] with x hx
    have ht := (measurePreserving_add_right (volume : Measure ℝ) ⟪n,x⟫).quasiMeasurePreserving.tendsto_ae.eventually hx
    filter_upwards [ht] with h hh
    intro hp hx0
    have hq := hh (by linarith : 0 < h+⟪n,x⟫) (by linarith : ⟪n,x⟫ < h+⟪n,x⟫)
    simpa only [add_sub_cancel_right] using hq
  have hMP : MeasurableSet {z : Plane × ℝ | P z.1 z.2} := by
    dsimp [P]
    measurability
  filter_upwards [(Measure.ae_ae_comm hMP).1 hP] with h hh
  exact fun hpos => hh.mono fun x hx => hx hpos

theorem exists_ordered_shifts {u : Plane → ℝ} (hu : Measurable u) {n : Plane} (hn : ‖n‖ = 1)
    (hord : ∀ s : ℝ, 0 < s → ∀ᵐ x, ⟪n,x⟫ < s → u (mirror n s x) ≤ u x) :
    ∃ t : ℕ → ℝ, (∀ i, 0 < t i ∧ t i ≤ 1) ∧ Tendsto t atTop (𝓝 0) ∧
      ∀ i, ∀ᵐ x : Plane, 0 < ⟪n,x⟫ → u (x+t i • n) ≤ u x := by
  let b (i : ℕ) := 1/((i:ℝ)+1)
  have hbpos (i : ℕ) : 0 < b i := by dsimp [b]; positivity
  have hsel (i : ℕ) := Measure.exists_mem_of_measure_ne_zero_of_ae
    (μ := (volume : Measure ℝ)) (s := Ioo 0 (b i / 2))
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_zero_iff.mpr (by linarith [hbpos i]))
    (ae_restrict_of_ae (ordered_translates hu hn hord))
  choose h hi hgood using hsel
  refine ⟨fun i => 2*h i,fun i => ?_, ?_,fun i => hgood i (hi i).1⟩
  · refine ⟨mul_pos (by norm_num) (hi i).1,?_⟩
    have hb : b i ≤ 1 := (div_le_one (by positivity : 0 < (i:ℝ)+1)).2 (by linarith [Nat.cast_nonneg (α := ℝ) i])
    linarith [(hi i).2]
  · apply squeeze_zero (fun i => mul_nonneg (by norm_num) (hi i).1.le)
      (fun i => show 2*h i ≤ b i by linarith [(hi i).2])
    exact tendsto_one_div_add_atTop_nhds_zero_nat

end BlaschkeLebesgue.DirectionalOrder

end

section

open Set Filter Function Metric MeasureTheory Topology

open scoped RealInnerProductSpace ENNReal ContDiff

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.Polarization BlaschkeLebesgue.ShapeVariation

namespace BlaschkeLebesgue.DirectionalOrder

theorem weak_test_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] ℝ →L[ℝ] ℝ) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {f : ℕ → Plane → E} {v : Plane → E} (hf : ∀ n, MemLp (f n) q volume) (hv : MemLp v q volume)
    (ht : Tendsto (fun n => lpNorm (f n-v) q volume) atTop (𝓝 0))
    {ψ : Plane → ℝ} (hψ : Continuous ψ) (hs : HasCompactSupport ψ) :
    Tendsto (fun n => ∫ x, B (f n x) (ψ x)) atTop (𝓝 (∫ x, B (v x) (ψ x))) := by
  let r := ENNReal.conjExponent q
  have : Fact (1 ≤ r) := ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent q) q⟩
  have hψm : MemLp ψ r volume := hψ.memLp_of_hasCompactSupport hs
  have hl : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hv.toLp v)) := by
    apply tendsto_iff_dist_tendsto_zero.2
    simpa only [dist_eq_norm,← MemLp.toLp_sub,Lp.norm_toLp,toReal_eLpNorm ((hf _).sub hv).1] using ht
  let A : Lp E q (volume : Measure Plane) →L[ℝ] Lp ℝ r volume →L[ℝ] ℝ := B.lpPairing volume q r
  have h := ((A.flip (hψm.toLp ψ)).continuous.tendsto _).comp hl
  change Tendsto (fun i => A ((hf i).toLp (f i)) (hψm.toLp ψ)) atTop (𝓝 (A (hv.toLp v) (hψm.toLp ψ))) at h
  have he {g : Plane → E} (hgm : MemLp g q volume) :
      A (hgm.toLp g) (hψm.toLp ψ) = ∫ x, B (g x) (ψ x) := by
    rw [show A = B.lpPairing volume q r from rfl,B.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hgm.coeFn_toLp,hψm.coeFn_toLp] with x hx hx' using by rw [hx,hx']
  simpa only [he] using h

theorem weak_integration_by_parts {p : ℝ} (hp : 1 ≤ p) {K : Set Plane} (hK : IsCompact K)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψs : HasCompactSupport ψ) (n : Plane) :
    (∫ x, ψ x * (G x n)) = -(∫ x, fderiv ℝ ψ x n * u x) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  obtain ⟨hu,hG,f,hf,htu,htG⟩ := hz
  have hc i : HasCompactSupport (f i) := hK.of_isClosed_subset (isClosed_tsupport _) ((hf i).2.trans interior_subset)
  have hfm i : MemLp (f i) (ENNReal.ofReal p) volume := (hf i).1.continuous.memLp_of_hasCompactSupport (hc i)
  have hDm i : MemLp (fderiv ℝ (f i)) (ENNReal.ofReal p) volume :=
    ((hf i).1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport ((hc i).fderiv ℝ)
  let B := (ContinuousLinearMap.mul ℝ ℝ).comp (ContinuousLinearMap.apply ℝ ℝ n)
  have h1 := weak_test_limit B hDm hG htG hψ.continuous hψs
  have hψd : Continuous (fun x => fderiv ℝ ψ x n) := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h2 := weak_test_limit (ContinuousLinearMap.mul ℝ ℝ) hfm hu htu hψd (hψs.fderiv_apply ℝ n)
  have he (i : ℕ) : (∫ x, ψ x * fderiv ℝ (f i) x n) = -(∫ x, fderiv ℝ ψ x n * f i x) := by
    let f' := fun x => fderiv ℝ (f i) x n
    have hf' : Continuous f' := ((hf i).1.continuous_fderiv (by simp)).clm_apply continuous_const
    exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := volume)
      (B := ContinuousLinearMap.mul ℝ ℝ) (v := n) (f := ψ) (g := f i)
      ((hψd.mul (hf i).1.continuous).integrable_of_hasCompactSupport ((hψs.fderiv_apply ℝ n).mul_right))
      ((hψ.continuous.mul hf').integrable_of_hasCompactSupport hψs.mul_right)
      ((hψ.continuous.mul (hf i).1.continuous).integrable_of_hasCompactSupport hψs.mul_right)
      (fun x _ => hψ.differentiable (by simp) x) (fun x _ => (hf i).1.differentiable (by simp) x)
  change Tendsto (fun i => ∫ x, fderiv ℝ (f i) x n * ψ x) atTop (𝓝 (∫ x, G x n * ψ x)) at h1
  change Tendsto (fun i => ∫ x, f i x * fderiv ℝ ψ x n) atTop (𝓝 (∫ x, u x * fderiv ℝ ψ x n)) at h2
  simp_rw [mul_comm _ (ψ _)] at h1
  simp_rw [mul_comm _ (fderiv ℝ ψ _ n)] at h2
  exact tendsto_nhds_unique (h1.congr he) h2.neg

end BlaschkeLebesgue.DirectionalOrder

end

section

open scoped RealInnerProductSpace

namespace BlaschkeLebesgue

private lemma scalar_picone {p x : ℝ} (hp : 1 < p) (hx : 0 ≤ x) :
    0 ≤ x ^ p + (p - 1) - p * x ∧ (x ^ p + (p - 1) - p * x = 0 ↔ x = 1) := by
  by_cases heq : x = 1
  · subst x
    simp
  · have hs : x - 1 ≠ 0 := sub_ne_zero.mpr heq
    have h := one_add_mul_self_lt_rpow_one_add (s := x - 1) (by linarith) hs hp
    rw [show 1 + (x - 1) = x by ring] at h
    have hpos : 0 < x ^ p + (p - 1) - p * x := by linarith
    exact ⟨hpos.le, iff_of_false hpos.ne' heq⟩

theorem picone_remainder {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p t : ℝ} (hp : 1 < p) (ht : 0 < t) (a b : E) :
    let r := ‖a‖ ^ p + (p - 1) * t ^ p * ‖b‖ ^ p -
      p * t ^ (p - 1) * ‖b‖ ^ (p - 2) * ⟪b, a⟫
    0 ≤ r ∧ (r = 0 ↔ a = t • b) := by
  dsimp only
  have hp' : 0 < p := zero_lt_one.trans hp
  by_cases hb0 : b = 0
  · subst b
    simp [Real.zero_rpow hp'.ne', Real.rpow_nonneg (norm_nonneg a),
      Real.rpow_eq_zero (norm_nonneg a) hp'.ne']
  have hb : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  let s := t * ‖b‖
  let x := ‖a‖ / s
  let k := p * t ^ (p - 1) * ‖b‖ ^ (p - 2)
  have hs : 0 < s := mul_pos ht hb
  have hx : 0 ≤ x := div_nonneg (norm_nonneg a) hs.le
  have hk : 0 < k := mul_pos (mul_pos hp' (Real.rpow_pos_of_pos ht _))
    (Real.rpow_pos_of_pos hb _)
  have hsp : 0 < s ^ p := Real.rpow_pos_of_pos hs _
  have hproduct : s ^ p * x ^ p = ‖a‖ ^ p := by
    dsimp [x]
    rw [Real.div_rpow (norm_nonneg a) hs.le, mul_div_cancel₀ _ hsp.ne']
  have hscale : s ^ p = t ^ p * ‖b‖ ^ p := Real.mul_rpow ht.le hb.le
  have hlinear : s ^ p * p * x = k * (‖b‖ * ‖a‖) := by
    rw [hscale]
    dsimp [x, s, k]
    rw [Real.rpow_sub ht, Real.rpow_sub hb, Real.rpow_one, Real.rpow_two]
    field_simp [ht.ne', hb.ne']
  have hdecomp : ‖a‖ ^ p + (p - 1) * t ^ p * ‖b‖ ^ p - k * ⟪b, a⟫ =
      s ^ p * (x ^ p + (p - 1) - p * x) + k * (‖b‖ * ‖a‖ - ⟪b, a⟫) := by
    linear_combination -hproduct - (p - 1) * hscale + hlinear
  rw [hdecomp]
  obtain ⟨hscalar, heq⟩ := scalar_picone hp hx
  have hcs := sub_nonneg.mpr (real_inner_le_norm b a)
  have hfirst := mul_nonneg hsp.le hscalar
  have hsecond := mul_nonneg hk.le hcs
  refine ⟨add_nonneg hfirst hsecond, ?_⟩
  constructor
  · intro hz
    have hfirst0 : s ^ p * (x ^ p + (p - 1) - p * x) = 0 := by linarith
    have hsecond0 : k * (‖b‖ * ‖a‖ - ⟪b, a⟫) = 0 := by linarith
    have hx1 := heq.mp ((mul_eq_zero.mp hfirst0).resolve_left hsp.ne')
    have hn : ‖a‖ = t * ‖b‖ := (div_eq_one_iff_eq hs.ne').mp hx1
    have hi : ⟪b, a⟫ = ‖b‖ * ‖a‖ :=
      (sub_eq_zero.mp ((mul_eq_zero.mp hsecond0).resolve_left hk.ne')).symm
    have hsq := norm_sub_sq_real a (t • b)
    rw [real_inner_smul_right, ← real_inner_comm a b, hi, norm_smul, Real.norm_of_nonneg ht.le,
      hn] at hsq
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (a - t • b)]))
  · intro hab
    have hn : ‖a‖ = s := by rw [hab, norm_smul, Real.norm_of_nonneg ht.le]
    have hx1 : x = 1 := (div_eq_one_iff_eq hs.ne').mpr hn
    have hi : ⟪b, a⟫ = ‖b‖ * ‖a‖ := by
      rw [hab, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg ht.le]
      ring
    rw [heq.mpr hx1, hi]
    ring

end BlaschkeLebesgue

end

section

open Filter Function Set

open scoped ContDiff Topology

open BlaschkeLebesgue.Polarization

namespace BlaschkeLebesgue.LogRegularization

noncomputable def floorShift (ε t : ℝ) : ℝ :=
  ε + clip (ε/4) (t+ε/2) - clip (ε/4) (ε/2)

theorem floorShift_smooth (ε : ℝ) : ContDiff ℝ ∞ (floorShift ε) :=
  (contDiff_const.add ((smooth_clip _).comp (contDiff_id.add contDiff_const))).sub contDiff_const

theorem floorShift_bound {ε : ℝ} (hε : 0 < ε) (t : ℝ) : ε/2 ≤ floorShift ε t := by
  have ha := (clip_bounds (by positivity : 0 < ε/4) (t+ε/2)).1
  have hb := (clip_bounds (by positivity : 0 < ε/4) (ε/2)).2.1
  rw [max_eq_right (by positivity : 0 ≤ ε/2)] at hb
  dsimp [floorShift]
  linarith

theorem floorShift_deriv (ε t : ℝ) : HasDerivAt (floorShift ε) (rise (ε/4) (t+ε/2)) t := by
  have h := (clip_deriv (ε/4) (t+ε/2)).comp t ((hasDerivAt_id t).add_const (ε/2))
  change HasDerivAt (fun x => ε+clip (ε/4) (x+ε/2)-clip (ε/4) (ε/2)) _ t
  simpa only [Function.comp_def,id_eq,mul_one] using (h.const_add ε).sub_const (clip (ε/4) (ε/2))

theorem floorShift_deriv_nonnegative {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    HasDerivAt (floorShift ε) 1 t := by
  have h := floorShift_deriv ε t
  rw [rise,Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by positivity : 0 < ε/4)).2 (by linarith))] at h
  exact h

theorem floorShift_eq {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) : floorShift ε t = t+ε := by
  have h : (∫ x in (0:ℝ)..t, (1:ℝ)) = floorShift ε t - floorShift ε 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => floorShift_deriv_nonnegative hε
      (by rw [uIcc_of_le ht] at hx; exact hx.1)) (continuous_const.intervalIntegrable ..)
  simpa [floorShift] using (show floorShift ε t = t+ε by
    have h₀ : floorShift ε 0 = ε := by simp [floorShift]
    rw [h₀] at h
    simp at h
    linarith)

noncomputable def reciprocal (p ε t : ℝ) : ℝ := floorShift ε t ^ (1-p)

theorem reciprocal_smooth {ε : ℝ} (hε : 0 < ε) (p : ℝ) : ContDiff ℝ ∞ (reciprocal p ε) :=
  (floorShift_smooth ε).rpow_const_of_ne fun t => (lt_of_lt_of_le (half_pos hε) (floorShift_bound hε t)).ne'

theorem reciprocal_deriv {ε : ℝ} (hε : 0 < ε) (p t : ℝ) :
    deriv (reciprocal p ε) t = rise (ε/4) (t+ε/2) * (1-p) * floorShift ε t ^ (-p) := by
  have hpos := lt_of_lt_of_le (half_pos hε) (floorShift_bound hε t)
  have h := ((floorShift_deriv ε t).rpow_const (p := 1-p) (Or.inl hpos.ne')).deriv
  change deriv (fun y => floorShift ε y ^ (1-p)) t = _
  simpa [show 1-p-1 = -p by ring,mul_comm,mul_left_comm,mul_assoc] using h

theorem reciprocal_deriv_bound {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) (t : ℝ) :
    ‖deriv (reciprocal p ε) t‖ ≤ (p-1)*(ε/2)^(-p) := by
  rw [reciprocal_deriv hε,Real.norm_eq_abs,abs_mul,abs_mul,
    abs_of_nonneg (show 0 ≤ rise (ε/4) (t+ε/2) from Real.smoothTransition.nonneg _),abs_of_nonpos (by linarith : 1-p ≤ 0),
    abs_of_nonneg (Real.rpow_nonneg ((half_pos hε).le.trans (floorShift_bound hε t)) _)]
  have h1 : rise (ε/4) (t+ε/2) ≤ 1 := Real.smoothTransition.le_one _
  have h2 := Real.rpow_le_rpow_of_nonpos (half_pos hε) (floorShift_bound hε t) (by linarith : -p ≤ 0)
  apply mul_le_mul _ h2 (Real.rpow_nonneg ((half_pos hε).le.trans (floorShift_bound hε t)) _) (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hp.le)]

theorem reciprocal_formula {p ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    reciprocal p ε t = (t+ε)^(1-p) ∧ deriv (reciprocal p ε) t = (1-p)*(t+ε)^(-p) := by
  refine ⟨by rw [reciprocal,floorShift_eq hε ht],?_⟩
  rw [reciprocal_deriv hε,floorShift_eq hε ht,rise,Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ (by positivity : 0 < ε/4)).2 (by linarith)),one_mul]

noncomputable def logShift (ε t : ℝ) : ℝ := Real.log (floorShift ε t) - Real.log ε

theorem logShift_smooth {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (logShift ε) :=
  ((floorShift_smooth ε).log (fun t => (lt_of_lt_of_le (half_pos hε) (floorShift_bound hε t)).ne')).sub contDiff_const

theorem logShift_zero {ε : ℝ} (hε : 0 < ε) : logShift ε 0 = 0 := by simp [logShift,floorShift_eq hε le_rfl]

theorem logShift_deriv {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    deriv (logShift ε) t = rise (ε/4) (t+ε/2) / floorShift ε t := by
  exact (((floorShift_deriv ε t).log (lt_of_lt_of_le (half_pos hε) (floorShift_bound hε t)).ne').sub_const _).deriv

theorem logShift_deriv_bound {ε : ℝ} (hε : 0 < ε) (t : ℝ) : ‖deriv (logShift ε) t‖ ≤ 1/(ε/2) := by
  rw [logShift_deriv hε,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (show 0 ≤ rise (ε/4) (t+ε/2) from Real.smoothTransition.nonneg _)
    ((half_pos hε).le.trans (floorShift_bound hε t)))]
  exact div_le_div₀ zero_le_one (Real.smoothTransition.le_one _) (half_pos hε) (floorShift_bound hε t)

theorem logShift_formula {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    logShift ε t = Real.log (t+ε) - Real.log ε ∧ deriv (logShift ε) t = 1/(t+ε) := by
  refine ⟨by rw [logShift,floorShift_eq hε ht],?_⟩
  rw [logShift_deriv hε,floorShift_eq hε ht,rise,Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ (by positivity : 0 < ε/4)).2 (by linarith))]

end BlaschkeLebesgue.LogRegularization

end

section

open Set Filter Function MeasureTheory Topology

open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.MixedBoundaryTests

open BlaschkeLebesgue.GroundStateConvexity BlaschkeLebesgue.LogRegularization

namespace BlaschkeLebesgue.LogEstimate

lemma flux_self {p : ℝ} (hp : 1 < p) (G : Plane →L[ℝ] ℝ) : flux p G G = ‖G‖^p := by
  rw [flux,real_inner_self_eq_norm_sq,LinearIsometryEquiv.norm_map]
  by_cases h : ‖G‖ = 0
  · simp [h, Real.zero_rpow (zero_lt_one.trans hp).ne']
  rw [← Real.rpow_two,← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))]
  congr 1
  ring

lemma flux_bound {p : ℝ} (hp : 1 < p) (G H : Plane →L[ℝ] ℝ) :
    |flux p G H| ≤ ‖G‖^(p-1)*‖H‖ := by
  by_cases h : G=0
  · simp [flux,h, Real.zero_rpow (sub_pos.mpr hp).ne']
  have hpos := norm_pos_iff.mpr h
  rw [flux,abs_mul,abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
  calc
    _ ≤ ‖G‖^(p-2)*(‖G‖*‖H‖) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hpos.le _)
      simpa only [LinearIsometryEquiv.norm_map] using abs_real_inner_le_norm
        ((InnerProductSpace.toDual ℝ Plane).symm G) ((InnerProductSpace.toDual ℝ Plane).symm H)
    _ = _ := by
      rw [← mul_assoc,← Real.rpow_add_one hpos.ne']
      ring_nf

theorem integrable_flux {p : ℝ} (hp : 1 < p) {G H : Plane → Plane →L[ℝ] ℝ}
    (hG : MemLp G (ENNReal.ofReal p) volume) (hH : MemLp H (ENNReal.ofReal p) volume)
    (hmG : Measurable G) (hmH : Measurable H) : Integrable (fun x => flux p (G x) (H x)) := by
  let W := fun x => ‖G x‖+‖H x‖
  have hi : Integrable (fun x => W x^p) := by
    have h := (hG.norm.add hH.norm).integrable_norm_rpow (by simp [zero_lt_one.trans hp]) ENNReal.ofReal_ne_top
    simpa only [W,Pi.add_apply,Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
      ENNReal.toReal_ofReal (zero_lt_one.trans hp).le] using h
  apply hi.mono' (by
    apply Measurable.aestronglyMeasurable
    unfold flux
    fun_prop)
  filter_upwards with x
  refine (flux_bound hp _ _).trans ?_
  by_cases hz : W x = 0
  · have hg : ‖G x‖ = 0 := by dsimp [W] at hz; linarith [norm_nonneg (H x),norm_nonneg (G x)]
    simp [hz,hg,Real.zero_rpow (sub_pos.mpr hp).ne',Real.zero_rpow (zero_lt_one.trans hp).ne']
  have hW : 0 ≤ W x := add_nonneg (norm_nonneg _) (norm_nonneg _)
  calc
    _ ≤ W x^(p-1)*W x := mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))
      (sub_nonneg.mpr hp.le)) (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _) (Real.rpow_nonneg hW _)
    _ = _ := by rw [← Real.rpow_add_one hz]; congr 1; ring

private lemma absorb {p C A : ℝ} (hp : 1 < p) (hC : 0 ≤ C) (hA : 0 ≤ A) :
    C*A^(p-1) ≤ ((p-1)/2)*A^p + C*(2*C/(p-1))^(p-1) := by
  let T := 2*C/(p-1)
  have hT : 0 ≤ T := div_nonneg (by positivity) (sub_pos.mpr hp).le
  rcases le_total A T with h|h
  · have hl := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hA h (sub_nonneg.mpr hp.le)) hC
    have hX := Real.rpow_nonneg hA p
    calc
      _ ≤ C*T^(p-1) := hl
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (by linarith) hX)
  · have hscale : C ≤ ((p-1)/2)*A := by
      have hh := (div_le_iff₀ (sub_pos.mpr hp)).1 h
      linarith
    have hAp : A^(p-1)*A = A^p := by
      rcases hA.eq_or_lt with ha|ha
      · simp [←ha,Real.zero_rpow (zero_lt_one.trans hp).ne']
      · rw [← Real.rpow_add_one ha.ne']; congr 1; ring
    have hl := mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg hA (p-1))
    have hb : 0 ≤ C*T^(p-1) := mul_nonneg hC (Real.rpow_nonneg hT _)
    calc
      _ ≤ ((p-1)/2)*(A^(p-1)*A) := by linarith only [hl,mul_right_comm ((p-1)/2) A (A^(p-1)),mul_assoc ((p-1)/2) (A^(p-1)) A]
      _ ≤ _ := by rw [hAp]; exact le_add_of_nonneg_right hb

private lemma test_flux_bound {p b η C : ℝ} (hp : 1 < p) (hb : 0 < b) (hη : 0 ≤ η)
    (hC : 0 ≤ C) (G Z : Plane →L[ℝ] ℝ) (hZ : ‖Z‖ ≤ C*η^((p-1)/p)) :
    flux p G ((η*((1-p)*b^(-p))) • G+b^(1-p) • Z) ≤
      -((p-1)/2)*(η*(‖G‖/b)^p) + C*(2*C/(p-1))^(p-1) := by
  have hp0 := zero_lt_one.trans hp
  let A := η^(1/p)*(‖G‖/b)
  have hA : 0 ≤ A := mul_nonneg (Real.rpow_nonneg hη _) (div_nonneg (norm_nonneg _) hb.le)
  have hAp : A^p = η*(‖G‖/b)^p := by
    rw [show A = _ from rfl,Real.mul_rpow (Real.rpow_nonneg hη _) (div_nonneg (norm_nonneg _) hb.le),
      ← Real.rpow_mul hη, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hAp' : A^(p-1) = η^((p-1)/p)*(‖G‖/b)^(p-1) := by
    rw [show A = _ from rfl,Real.mul_rpow (Real.rpow_nonneg hη _) (div_nonneg (norm_nonneg _) hb.le),
      ← Real.rpow_mul hη]
    ring_nf
  have h1 : b^(-p)*‖G‖^p = (‖G‖/b)^p := by
    rw [Real.div_rpow (norm_nonneg _) hb.le, Real.rpow_neg hb.le, div_eq_mul_inv, mul_comm]
  have h2 : b^(1-p)*‖G‖^(p-1) = (‖G‖/b)^(p-1) := by
    rw [show 1-p = -(p-1) by ring,Real.rpow_neg hb.le,Real.div_rpow (norm_nonneg _) hb.le,
      div_eq_mul_inv,mul_comm]
  have hcross : b^(1-p)*flux p G Z ≤ C*A^(p-1) := by
    calc
      _ ≤ b^(1-p)*(‖G‖^(p-1)*‖Z‖) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (flux_bound hp _ _)) (Real.rpow_nonneg hb.le _)
      _ = (‖G‖/b)^(p-1)*‖Z‖ := by rw [← mul_assoc,h2]
      _ ≤ (‖G‖/b)^(p-1)*(C*η^((p-1)/p)) :=
        mul_le_mul_of_nonneg_left hZ (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hb.le) _)
      _ = _ := by rw [hAp']; ring
  rw [flux_add_smul,flux_self hp]
  have hmain : η*((1-p)*b^(-p))*‖G‖^p = -(p-1)*(η*(‖G‖/b)^p) := by rw [← h1]; ring
  rw [hmain]
  have hbound := absorb hp hC hA
  rw [hAp] at hbound
  linarith

theorem log_caccioppoli {p : ℝ} (hp : 1 < p) {K : Set Plane} (hK : IsCompact K)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (hu : Measurable u) (hG : Measurable G) (hnn : ∀ᵐ x, 0 ≤ u x)
    (hlambda : 0 ≤ firstEigenvalue K p)
    (he : (∫ x, ‖G x‖^p) = firstEigenvalue K p * (∫ x, |u x|^p))
    {η : Plane → ℝ} (hη : ContDiff ℝ ∞ η) (hsη : tsupport η ⊆ interior K)
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    {C : ℝ} (hC : 0 ≤ C) (hDη : ∀ x, ‖fderiv ℝ η x‖ ≤ C*(η x)^((p-1)/p)) :
    ∃ B : ℝ, ∀ ε : ℝ, 0 < ε → (∫ x, η x*(‖G x‖/(u x+ε))^p) ≤ B := by
  have hp0 := zero_lt_one.trans hp
  let T := C*(2*C/(p-1))^(p-1)
  let compact := tsupport η
  have hcompact : IsCompact compact := hK.of_isClosed_subset (isClosed_tsupport _) (hsη.trans interior_subset)
  let W := compact.indicator fun _ => T
  have hW : Integrable W := (integrable_indicator_iff hcompact.measurableSet).2
    (integrableOn_const hcompact.measure_lt_top.ne)
  refine ⟨(∫ x, W x)/((p-1)/2),?_⟩
  intro ε hε
  let F := reciprocal p ε
  have hF : ContDiff ℝ ∞ F := reciprocal_smooth hε p
  have hFb := reciprocal_deriv_bound hp hε
  let C₀ : ℝ≥0 := ⟨(p-1)*(ε/2)^(-p),mul_nonneg (sub_nonneg.mpr hp.le) (Real.rpow_nonneg (half_pos hε).le _)⟩
  have hZ := hz.localized_comp hK hp.le hF (C := C₀) hFb hη hsη
  let v := fun x => η x*F (u x)
  let H := fun x => (η x*deriv F (u x)) • G x + F (u x) • fderiv ℝ η x
  have hv : Measurable v := hη.continuous.measurable.mul (hF.continuous.measurable.comp hu)
  have hHm : Measurable H := ((hη.continuous.measurable.mul ((hF.continuous_deriv (by simp)).measurable.comp hu)).smul hG).add
    ((hF.continuous.measurable.comp hu).smul (hη.continuous_fderiv (by simp)).measurable)
  have hw := ground_state_weak_equation hK hp hz hZ hu hv hG hHm he
  have hnon : 0 ≤ ∫ x, flux p (G x) (H x) := by
    rw [show (∫ x, flux p (G x) (H x)) = _ from hw]
    apply mul_nonneg hlambda (integral_nonneg_of_ae _)
    filter_upwards [hnn] with x hx
    exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (mul_nonneg hx (mul_nonneg (hη0 _)
      (Real.rpow_nonneg (lt_of_lt_of_le (half_pos hε) (floorShift_bound hε _)).le _)))
  let E := fun x => η x*(‖G x‖/(u x+ε))^p
  have hηm := hη.continuous.measurable
  have hEI : Integrable E := by
    have hgI := energy_integrable hp0 hz.2.1
    apply (hgI.const_mul (ε^(-p))).mono' (by apply Measurable.aestronglyMeasurable; dsimp [E]; fun_prop)
    filter_upwards [hnn] with x hx
    have hpos : 0 < u x+ε := by linarith
    change ‖η x*(‖G x‖/(u x+ε))^p‖ ≤ ε^(-p)*‖G x‖^p
    rw [Real.norm_of_nonneg (mul_nonneg (hη0 x) (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hpos.le) _)),
      Real.div_rpow (norm_nonneg _) hpos.le,div_eq_mul_inv,← Real.rpow_neg hpos.le]
    have hεb := Real.rpow_le_rpow_of_nonpos hε (le_add_of_nonneg_left hx) (by linarith : -p ≤ 0)
    calc
      _ ≤ ‖G x‖^p*(u x+ε)^(-p) := mul_le_of_le_one_left (by positivity) (hη1 _)
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hεb (Real.rpow_nonneg (norm_nonneg _) _)
  have hle : (∫ x, flux p (G x) (H x)) ≤ ∫ x, -((p-1)/2)*E x + W x := by
    apply integral_mono_ae (integrable_flux hp hz.2.1 hZ.2.1 hG hHm) ((hEI.const_mul _).add hW)
    filter_upwards [hnn] with x hx
    have hband := reciprocal_formula (p := p) hε hx
    by_cases hxS : x ∈ compact
    · change flux p (G x) (((η x*deriv (reciprocal p ε) (u x)) • G x)+reciprocal p ε (u x) • fderiv ℝ η x) ≤ _
      rw [hband.1,hband.2]
      simpa only [E,W,indicator_of_mem hxS,T,Pi.add_apply] using
        test_flux_bound hp (add_pos_of_nonneg_of_pos hx hε) (hη0 x) hC (G x) (fderiv ℝ η x) (hDη x)
    · have hηx := image_eq_zero_of_notMem_tsupport hxS
      have hdηx := fderiv_of_notMem_tsupport ℝ hxS
      simp [W,E,hxS, hηx,hdηx,flux]
  rw [integral_add (hEI.const_mul _) hW,integral_const_mul] at hle
  apply (le_div_iff₀ (by linarith : 0 < (p-1)/2)).2
  change (∫ x, E x)*((p-1)/2) ≤ _
  linarith

end BlaschkeLebesgue.LogEstimate

end

section

open Set Filter MeasureTheory Function

open scoped Topology ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.GroundStateConvexity BlaschkeLebesgue.Polarization

namespace BlaschkeLebesgue.ShapeVariation

theorem ZeroTraceTrial.vanishes {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 0 < p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G) :
    ∀ᵐ x, x ∉ interior K → u x = 0 ∧ G x = 0 := by
  obtain ⟨hm,hG,f,hf,hu,hg⟩ := hz
  have hcp (n : ℕ) : HasCompactSupport (f n) := hK.of_isClosed_subset (isClosed_tsupport _)
    ((hf n).2.trans interior_subset)
  have hfm (n : ℕ) : MemLp (f n) (ENNReal.ofReal p) volume :=
    (hf n).1.continuous.memLp_of_hasCompactSupport (hcp n)
  have hgm (n : ℕ) : MemLp (fderiv ℝ (f n)) (ENNReal.ofReal p) volume :=
    ((hf n).1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport ((hcp n).fderiv ℝ)
  obtain ⟨σ,_,hσ⟩ := SymmetricMinimizers.exists_ae_subseq hp hfm hm hu
  obtain ⟨τ,_,hτ⟩ := SymmetricMinimizers.exists_ae_subseq hp hgm hG hg
  filter_upwards [hσ,hτ] with x hx hGx
  intro hout
  have hv (n : ℕ) : f n x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hout ((hf n).2 h))
  have hd (n : ℕ) : fderiv ℝ (f n) x = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hout ((hf n).2 (tsupport_fderiv_subset ℝ h)))
  exact ⟨tendsto_nhds_unique hx (by simpa only [hv] using (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ)))),
    tendsto_nhds_unique hGx (by simpa only [hd] using (tendsto_const_nhds (x := (0 : Plane →L[ℝ] ℝ)) (f := atTop (α := ℕ))))⟩

theorem pflux_mono {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p : ℝ} (hp : 1 < p) (x y : V) :
    0 ≤ ‖x‖^(p-2)*⟪x,x-y⟫-‖y‖^(p-2)*⟪y,x-y⟫ := by
  have h1 := (BlaschkeLebesgue.picone_remainder (t := 1) hp zero_lt_one x y).1
  have h2 := (BlaschkeLebesgue.picone_remainder (t := 1) hp zero_lt_one y x).1
  simp only [Real.one_rpow,mul_one] at h1 h2
  have he (z : V) : ‖z‖^(p-2)*‖z‖^2 = ‖z‖^p := by
    by_cases hz : z=0
    · simp [hz,Real.zero_rpow (zero_lt_one.trans hp).ne']
    have hpos := norm_pos_iff.mpr hz
    rw [← Real.rpow_two,←Real.rpow_add hpos]
    congr 1
    ring
  simp only [inner_sub_right,real_inner_self_eq_norm_sq,mul_sub,he]
  nlinarith [show 0 < p from zero_lt_one.trans hp]

theorem ZeroTraceTrial.value_integrable {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1 ≤ p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G) : Integrable u := by
  have hi := ((hz.1.locallyIntegrable (ENNReal.one_le_ofReal.mpr hp)).integrableOn_isCompact hK).integrable_indicator hK.measurableSet
  apply hi.congr
  filter_upwards [hz.vanishes hK (zero_lt_one.trans_le hp)] with x hx
  by_cases h : x ∈ K
  · exact indicator_of_mem h _
  · rw [indicator_of_notMem h,(hx (fun h' => h (interior_subset h'))).1]

private noncomputable abbrev gradVector (D : Plane →L[ℝ] ℝ) := (InnerProductSpace.toDual ℝ Plane).symm D

theorem below_strict_barrier {K : Set Plane} (hK : IsCompact K) {p M c : ℝ} (hp : 1 < p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (hu : Measurable u) (hg : Measurable G) (hn : ∀ᵐ x, 0 ≤ u x ∧ u x ≤ M)
    (hlam : 0 ≤ firstEigenvalue K p)
    (he : (∫ x, ‖G x‖^p) = firstEigenvalue K p*(∫ x, |u x|^p))
    {b : Plane → ℝ} (hb : ContDiff ℝ ∞ b) (hb0 : ∀ x, 0 ≤ b x) (hbc : HasCompactSupport b)
    (hstrict : firstEigenvalue K p*M^(p-1) < c)
    (hbar : ∀ (v : Plane → ℝ) (H : Plane → Plane →L[ℝ] ℝ), ZeroTraceTrial K p v H →
      (∀ x, 0 ≤ v x) → c*(∫ x, v x) ≤ ∫ x, MixedBoundaryTests.flux p (fderiv ℝ b x) (H x)) :
    ∀ᵐ x, u x ≤ b x := by
  have hp0 := zero_lt_one.trans hp
  have hdb := (hb.continuous_fderiv (by simp)).measurable
  have hdbm : MemLp (fderiv ℝ b) (ENNReal.ofReal p) volume :=
    (hb.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hbc.fderiv ℝ)
  have hzero (ε : ℝ) (hε : 0 < ε) : ∀ᵐ x, clip ε (u x-b x) = 0 := by
    let v (x : Plane) := clip ε (u x-b x)
    let H (x : Plane) := rise ε (u x-b x) • (G x-fderiv ℝ b x)
    have hpos (x : Plane) : 0 ≤ v x := (clip_bounds hε _).1
    have hder (t : ℝ) := (clip_deriv ε t).deriv
    have hv : ZeroTraceTrial K p v H := by
      simpa only [hder,Function.comp_def,v,H,Pi.sub_apply] using hz.barrier_test hK hp.le hb hb0 hbc
        (smooth_clip ε) (fun t ht => clip_zero hε (ht.trans hε.le)) (C := 1)
        (fun t => by rw [hder,rise,Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _)
    have hvm : Measurable v := (smooth_clip ε).continuous.measurable.comp (hu.sub hb.continuous.measurable)
    have hHm : Measurable H := ((smooth_rise ε).continuous.measurable.comp
      (hu.sub hb.continuous.measurable)).smul (hg.sub hdb)
    have hlow := hbar v H hv hpos
    have hupper := ground_state_weak_equation hK hp hz hv hu hvm hg hHm he
    have hflux : (∫ x, MixedBoundaryTests.flux p (fderiv ℝ b x) (H x)) ≤ ∫ x, MixedBoundaryTests.flux p (G x) (H x) := by
      apply integral_mono (LogEstimate.integrable_flux hp hdbm hv.2.1 hdb hHm) (LogEstimate.integrable_flux hp hz.2.1 hv.2.1 hg hHm)
      intro x
      have h := pflux_mono hp (gradVector (G x)) (gradVector (fderiv ℝ b x))
      simp only [gradVector,LinearIsometryEquiv.norm_map] at h
      have hm : 0 ≤ rise ε (u x-b x) := Real.smoothTransition.nonneg _
      simp only [MixedBoundaryTests.flux,H,map_smul,map_sub,real_inner_smul_right]
      nlinarith only [mul_nonneg hm h]
    have hi := hv.value_integrable hK hp.le
    let W (x : Plane) := |u x|^(p-2)*(u x*v x)
    have hraw : ∀ᵐ x, 0 ≤ W x ∧ W x ≤ M^(p-1)*v x := by
      filter_upwards [hn] with x hx
      have hpow : |u x|^(p-2)*u x = (u x)^(p-1) := by
        rw [abs_of_nonneg hx.1]
        obtain hh | hh := hx.1.eq_or_lt
        · rw [←hh,mul_zero,Real.zero_rpow (sub_pos.mpr hp).ne']
        · rw [←Real.rpow_add_one hh.ne']; congr 1; ring
      simp only [W,←mul_assoc,hpow]
      exact ⟨mul_nonneg (Real.rpow_nonneg hx.1 _) (hpos _),mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hx.1 hx.2 (sub_nonneg.mpr hp.le)) (hpos _)⟩
    have hiW : Integrable W := (hi.const_mul (M^(p-1))).mono'
      (((hu.abs.pow_const _).mul (hu.mul hvm)).aestronglyMeasurable)
      (hraw.mono fun x hx => by rw [Real.norm_of_nonneg hx.1]; exact hx.2)
    have hwi := integral_mono_ae hiW (hi.const_mul (M^(p-1))) (hraw.mono fun x hx => hx.2)
    rw [integral_const_mul] at hwi
    have hright : firstEigenvalue K p*(∫ x, W x) ≤ (firstEigenvalue K p*M^(p-1))*(∫ x, v x) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hwi hlam
    change (∫ x, MixedBoundaryTests.flux p (G x) (H x)) = firstEigenvalue K p*(∫ x, W x) at hupper
    have htot := (hlow.trans hflux).trans (hupper.trans_le hright)
    apply (integral_eq_zero_iff_of_nonneg_ae (.of_forall hpos) hi).mp
    exact (integral_nonneg hpos).antisymm' (by nlinarith only [htot,hstrict])
  let ε (j : ℕ) := 1/((j:ℝ)+1)
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  filter_upwards [ae_all_iff.mpr fun j => hzero (ε j) (hε j)] with x hx
  have hlim : Tendsto (fun j => 2*ε j) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  have hle : u x-b x ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun j => by
    have h := (clip_bounds (hε j) (u x-b x)).2.2; rw [hx j] at h
    linarith [le_max_right 0 (u x-b x)]
  exact sub_nonpos.mp hle

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Filter Function MeasureTheory Topology Metric

open scoped RealInnerProductSpace NNReal ENNReal ContDiff

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.ComparisonCells

open BlaschkeLebesgue.CircleReflection BlaschkeLebesgue.Polarization

open BlaschkeLebesgue.Caps

namespace BlaschkeLebesgue.MixedBoundaryTests.Cell

variable {K : Set Plane} (D : Cell K)

def region (i : Fin 2) : Set Plane :=
  {x | 0<D.X i x ∧ D.X i x<D.X (1-i) x} ∩ ball D.c 1

theorem open_region (i : Fin 2) : IsOpen (D.region i) :=
  ((isOpen_lt continuous_const (D.smooth_X i).continuous).inter
    (isOpen_lt (D.smooth_X i).continuous (D.smooth_X (1-i)).continuous)).inter isOpen_ball

theorem region_interior (i : Fin 2) : D.region i ⊆ interior K := by
  intro x hx
  apply D.cone_inside ⟨?_,hx.2⟩
  have hs := hx.1
  fin_cases i
  · exact ⟨_,_,hs.1.le,hs.1.le.trans hs.2.le,coord_expansion D.independent x⟩
  · exact ⟨_,_,hs.1.le.trans hs.2.le,hs.1.le,coord_expansion D.independent x⟩

theorem disk_reflected (x : Plane) : D.E x∈ball D.c 1 ↔ x∈ball D.c 1 := by
  simp only [mem_ball]
  conv_lhs => rw [←D.fixed_c,D.E.dist_map]

theorem reflected_region (i : Fin 2) (x : Plane) : D.E x∈D.region (1-i) ↔ x∈D.region i := by
  have hc := coeff_reflection D.independent D.fixed_q x
  change D.X 0 (D.E x)=D.X 1 x ∧ D.X 1 (D.E x)=D.X 0 x at hc
  fin_cases i <;> change (_ ∧ _) ∧ D.E x∈ball D.c 1 ↔ (_ ∧ _) ∧ x∈ball D.c 1
  · change (0<D.X 1 (D.E x) ∧ D.X 1 (D.E x)<D.X 0 (D.E x)) ∧ _ ↔ _
    rw [hc.1,hc.2,D.disk_reflected]
    rfl
  · change (0<D.X 0 (D.E x) ∧ D.X 0 (D.E x)<D.X 1 (D.E x)) ∧ _ ↔ _
    rw [hc.1,hc.2,D.disk_reflected]
    rfl

theorem fields_outside {p : ℝ} (hp : 0<p) (hK : IsCompact K) {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ}
    (hz : ZeroTraceTrial K p u G) :
    ∀ᵐ x, x∉ball D.c 1 → u x=0 ∧ G x=0 ∧ u (D.E x)=0 ∧ G (D.E x)=0 := by
  have h := hz.vanishes hK hp
  filter_upwards [h,(rigid_measurePreserving D.E).quasiMeasurePreserving.tendsto_ae.eventually h] with x hx hy
  intro hxo
  have hp1 := hx (fun hi => hxo (D.body_inside hi))
  have hp2 := hy (fun hi => hxo ((D.disk_reflected x).mp (D.body_inside hi)))
  exact ⟨hp1.1,hp1.2,hp2⟩

theorem test_measurable (i : Fin 2) {u : Plane→ℝ} (hu : Measurable u) {J : ℝ×ℝ→ℝ} (hJ : Continuous J) :
    Measurable (D.halfTest i J u) :=
  Measurable.ite (measurableSet_lt (D.smooth_X i).continuous.measurable (D.smooth_X _).continuous.measurable)
    (hJ.measurable.comp (hu.prodMk (hu.comp D.E.continuous.measurable))) measurable_const

theorem gradient_measurable (i : Fin 2) {u : Plane→ℝ} (hu : Measurable u) {G : Plane→Plane→L[ℝ]ℝ}
    (hG : Measurable G) {J : ℝ×ℝ→ℝ} (hJ : ContDiff ℝ ∞ J) : Measurable (D.testGradient i J u G) := by
  have hW (a : ℝ×ℝ) : Measurable (fun x => fderiv ℝ J (u x,u (D.E x)) a) :=
    ((hJ.continuous_fderiv (by simp)).clm_apply continuous_const).measurable.comp
      (hu.prodMk (hu.comp D.E.continuous.measurable))
  have hR : Measurable (reflectedG D.E G) :=
    ((ContinuousLinearMap.compL ℝ Plane Plane ℝ).flip D.E.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap).continuous.measurable.comp
      (hG.comp D.E.continuous.measurable)
  exact Measurable.ite (measurableSet_lt (D.smooth_X i).continuous.measurable (D.smooth_X _).continuous.measurable)
    (((hW (1,0)).smul hG).add ((hW (0,1)).smul hR)) measurable_const

theorem test_outside {p : ℝ} (hp : 0<p) (hK : IsCompact K) {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ}
    (hz : ZeroTraceTrial K p u G) (i : Fin 2) {J : ℝ×ℝ→ℝ} (hJ : J (0,0)=0) :
    ∀ᵐ x, x∉ball D.c 1 → D.halfTest i J u x=0 ∧ D.testGradient i J u G x=0 := by
  filter_upwards [D.fields_outside hp hK hz] with x hx
  intro ho
  obtain ⟨h1,h2,h3,h4⟩ := hx ho
  simp [halfTest,testGradient,reflectedG,h1,h2,h3,h4,hJ]

theorem test_mem {K : Set Plane} (D : Cell K) (hK : IsCompact K) {p : ℝ} (hp : 1≤p)
    {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ} (hz : ZeroTraceTrial K p u G) (i : Fin 2)
    {J : ℝ×ℝ→ℝ} (hJ : ContDiff ℝ ∞ J) (hcJ : HasCompactSupport J) {δ : ℝ} (hδ : 0<δ)
    (hflat : ∀ a b, |b-a|≤δ → J (a,b)=0) :
    MemLp (D.halfTest i J u) (ENNReal.ofReal p) volume ∧ MemLp (D.testGradient i J u G) (ENNReal.ofReal p) volume := by
  obtain ⟨hm,hG,f,hf,h1,h2⟩ := hz
  have hc n : HasCompactSupport (f n) := hK.of_isClosed_subset (isClosed_tsupport _) ((hf n).2.trans interior_subset)
  obtain ⟨_,_,hval,hgrad⟩ := D.halfTest_strong i hp
    ⟨fun n => (hf n).1.continuous.memLp_of_hasCompactSupport (hc n),hm,h1⟩ (fun n => (hf n).1)
    ⟨fun n => ((hf n).1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport ((hc n).fderiv ℝ),hG,h2⟩
    hJ hcJ hδ hflat
  exact ⟨hval.mem,hgrad.mem⟩

end BlaschkeLebesgue.MixedBoundaryTests.Cell

end

section

open Set Filter Function MeasureTheory Topology Metric

open scoped RealInnerProductSpace NNReal ENNReal ContDiff

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.ComparisonCells BlaschkeLebesgue.LogEstimate

open BlaschkeLebesgue.GroundStateConvexity

namespace BlaschkeLebesgue.MixedBoundaryTests

theorem integrable_mass {p : ℝ} (hp : 1<p) {u v : Plane→ℝ}
    (hu : MemLp u (ENNReal.ofReal p) volume) (hv : MemLp v (ENNReal.ofReal p) volume)
    (hum : Measurable u) (hvm : Measurable v) : Integrable (fun x => mass p (u x) (v x)) := by
  let W (x : Plane) := ‖u x‖+‖v x‖
  have hi := energy_integrable (zero_lt_one.trans hp) (hu.norm.add hv.norm)
  refine hi.mono' (by apply Measurable.aestronglyMeasurable; unfold mass; fun_prop) (.of_forall fun x => ?_)
  have hW : 0≤W x := add_nonneg (norm_nonneg _) (norm_nonneg _)
  change ‖mass p (u x) (v x)‖ ≤ ‖W x‖^p
  rw [Real.norm_of_nonneg hW]
  by_cases hu0 : u x=0
  · simp [mass,hu0,Real.rpow_nonneg hW]
  have ha := abs_pos.mpr hu0
  have hW' : 0<W x := by dsimp [W]; positivity
  rw [mass,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg ha.le _),abs_mul,←mul_assoc,
    ←Real.rpow_add_one ha.ne',show p-2+1=p-1 by ring]
  calc
    _ ≤ W x^(p-1)*W x := mul_le_mul (Real.rpow_le_rpow ha.le
      (le_add_of_nonneg_right (norm_nonneg (v x))) (sub_nonneg.mpr hp.le))
      (le_add_of_nonneg_left (norm_nonneg (u x))) (abs_nonneg _) (Real.rpow_nonneg hW _)
    _ = _ := by rw [←Real.rpow_add_one hW'.ne']; congr 1; ring

private theorem zeroTrace_congr {K : Set Plane} {p : ℝ} {v w : Plane→ℝ} {G H : Plane→Plane→L[ℝ]ℝ}
    (h : ZeroTraceTrial K p v G) (hv : v=ᵐ[volume]w) (hG : G=ᵐ[volume]H) : ZeroTraceTrial K p w H := by
  obtain ⟨hm,hgm,f,hf,h1,h2⟩ := h
  have hm' := (memLp_congr_ae hv).mp hm
  have hgm' := (memLp_congr_ae hG).mp hgm
  have aux {V : Type} [NormedAddCommGroup V] {a b c : Plane→V} (hab : a=ᵐ[volume]b) :
      lpNorm (c-a) (ENNReal.ofReal p) volume=lpNorm (c-b) (ENNReal.ofReal p) volume := by
    have he := Filter.EventuallyEq.rfl (f := c) |>.sub hab
    by_cases ha : AEStronglyMeasurable (c-a) volume
    · rw [←toReal_eLpNorm ha,←toReal_eLpNorm (ha.congr he),eLpNorm_congr_ae he]
    · rw [lpNorm_of_not_aestronglyMeasurable ha,lpNorm_of_not_aestronglyMeasurable (fun h => ha (h.congr he.symm))]
  exact ⟨hm',hgm',f,hf,h1.congr (fun _ => aux hv),h2.congr (fun _ => aux hG)⟩

noncomputable def layer (j : ℕ) (t : ℝ) : ℝ := Real.smoothTransition ((j+1:ℝ)*t-1)

theorem layer_smooth (j : ℕ) : ContDiff ℝ ∞ (layer j) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem layer_zero (j : ℕ) {t : ℝ} (ht : t≤0) : layer j t=0 ∧ deriv (layer j) t=0 := by
  have h : (j+1:ℝ)*t-1 < 0 := by linarith [mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ)≤j+1 by positivity) ht]
  have hc : Continuous (fun t : ℝ => (j+1:ℝ)*t-1) := by fun_prop
  have he : layer j =ᶠ[𝓝 t] fun _ => 0 := (hc.continuousAt.eventually_lt_const h).mono
    fun _ hx => Real.smoothTransition.zero_of_nonpos hx.le
  exact ⟨he.eq_of_nhds,he.deriv_eq.trans (deriv_const ..)⟩

theorem layer_rising (j : ℕ) (t : ℝ) : 0≤deriv (layer j) t := by
  apply Monotone.deriv_nonneg
  intro a b hab
  exact Real.smoothTransition.monotone (sub_le_sub_right
    (mul_le_mul_of_nonneg_left hab (show (0:ℝ)≤j+1 by positivity)) _)

theorem layer_limit {t : ℝ} (ht : 0<t) : Tendsto (fun j => layer j t) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2/t)
  filter_upwards [h] with j hj
  symm
  apply Real.smoothTransition.one_of_one_le
  have hj' := (div_le_iff₀ ht).mp hj
  linarith

private theorem layer_deriv_bounded (j : ℕ) : ∃ C : ℝ, ∀ t, ‖deriv (layer j) t‖ ≤ C := by
  let R := (2:ℝ)/(j+1)
  have hc := (layer_smooth j).continuous_deriv (by simp)
  obtain ⟨C,hC⟩ := (isCompact_Icc (α := ℝ) (a := 0) (b := R)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0,fun t => ?_⟩
  rcases le_total t 0 with h | h
  · rw [(layer_zero j h).2,norm_zero]; exact le_max_right _ _
  by_cases ht : t≤R
  · exact (hC _ ⟨h,ht⟩).trans (le_max_left _ _)
  have hR : 1<(j+1:ℝ)*t-1 := by
    have := (div_lt_iff₀ (show (0:ℝ)<j+1 by positivity)).mp (lt_of_not_ge ht : R<t)
    linarith only [this,mul_comm (j+1:ℝ) t]
  have hx : Continuous (fun t : ℝ => (j+1:ℝ)*t-1) := by fun_prop
  have he : layer j=ᶠ[𝓝 t] fun _ => 1 := (hx.continuousAt.eventually_const_lt hR).mono
    fun _ hy => Real.smoothTransition.one_of_one_le hy.le
  rw [he.deriv_eq,deriv_const,norm_zero]; exact le_max_right _ _

namespace Cell

variable {K : Set Plane} (D : Cell K)

theorem layer_derivative (j : ℕ) (x : Plane) :
    fderiv ℝ (layer j ∘ D.X 0) x=deriv (layer j) (D.X 0 x) • coeff D.independent 0 := by
  have hcoord : HasFDerivAt (D.X 0) (coeff D.independent 0) x := by
    change HasFDerivAt (fun y => coeff D.independent 0 (y-D.q)) _ x
    simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using
      ((coeff D.independent 0).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const D.q))
  exact (((layer_smooth j).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x hcoord).fderiv

theorem signed_equation (hK : IsCompact K) {p : ℝ} (hp : 1<p) {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ}
    (hz : ZeroTraceTrial K p u G) (hu : Measurable u) (hg : Measurable G)
    (he : (∫ x, ‖G x‖^p)=firstEigenvalue K p*(∫ x, |u x|^p))
    (hSign : ∀ᵐ x ∂volume.restrict (D.region 0), flux p (G x) (coeff D.independent 0) ≤ 0)
    {J : ℝ×ℝ→ℝ} (hJ : ContDiff ℝ ∞ J) (hcJ : HasCompactSupport J) {δ : ℝ} (hδ : 0<δ)
    (hflat : ∀ a b, |b-a|≤δ → J (a,b)=0) (hpos : ∀ x, 0≤J x) :
    firstEigenvalue K p*(∫ x in D.region 0, mass p (u x) (D.halfTest 0 J u x)) ≤
      ∫ x in D.region 0, flux p (G x) (D.testGradient 0 J u G x) := by
  let F := D.region 0
  let v := D.halfTest 0 J u
  let H := D.testGradient 0 J u G
  let χ (j : ℕ) := layer j ∘ D.X 0
  let N (j : ℕ) := fderiv ℝ (χ j)
  have hF := (D.open_region 0).measurableSet
  have hχ (j) : ContDiff ℝ ∞ (χ j) := (layer_smooth j).comp (D.smooth_X 0)
  have hN j x : N j x=deriv (layer j) (D.X 0 x) • coeff D.independent 0 := D.layer_derivative _ _
  have hNb j : ∃ C : ℝ, ∀ x, ‖N j x‖≤C := by
    obtain ⟨C,hC⟩ := layer_deriv_bounded j
    exact ⟨C*‖coeff D.independent 0‖,fun x => by rw [hN,norm_smul]; exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)⟩
  have htest (j) : ZeroTraceTrial K p (F.indicator (fun x => χ j x*v x))
      (F.indicator (fun x => χ j x • H x+v x • N j x)) := by
    have h := D.weak_signed_test hK hp.le hz hJ hcJ hδ hflat (layer_smooth j)
      (fun _ ht => (layer_zero j ht).1) ⟨1,fun x => by rw [layer,Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _⟩ (hNb j)
    have hout := D.test_outside (zero_lt_one.trans hp) hK hz 0 (J := J) (hflat 0 0 (by simpa using hδ.le))
    have happ : ∀ᵐ x, x∉F → χ j x*v x=0 ∧ χ j x • H x+v x • N j x=0 := by
      filter_upwards [hout] with x hx hxo
      by_cases hb : x∈ball D.c 1
      · by_cases hs : 0<D.X 0 x
        · have hh : ¬D.X 0 x<D.X (1-0) x := fun hi => hxo ⟨⟨hs,hi⟩,hb⟩
          simp only [v,H,halfTest,testGradient,if_neg hh,mul_zero,smul_zero,zero_smul,add_zero,and_self]
        · obtain ⟨h1,h2⟩ := layer_zero j (le_of_not_gt hs)
          simp [χ,h1,hN,h2]
      · obtain ⟨h1,h2⟩ := hx hb
        simp [v,H,h1,h2]
    apply zeroTrace_congr h
    · filter_upwards [happ] with x hx
      change χ j x*v x=F.indicator (fun y => χ j y*v y) x
      by_cases hxf : x∈F
      · rw [indicator_of_mem hxf]
      · rw [indicator_of_notMem hxf]; exact (hx hxf).1
    · filter_upwards [happ] with x hx
      change χ j x • H x+v x • N j x=F.indicator (fun y => χ j y • H y+v y • N j y) x
      by_cases hxf : x∈F
      · rw [indicator_of_mem hxf]
      · exact (hx hxf).2.trans (indicator_of_notMem hxf _).symm
  obtain ⟨hvm,hHm⟩ := D.test_mem hK hp.le hz 0 hJ hcJ hδ hflat
  have hvmeas : Measurable v := D.test_measurable 0 hu hJ.continuous
  have hHmeas : Measurable H := D.gradient_measurable 0 hu hg hJ
  have hNmeas j : Measurable (N j) := ((hχ j).continuous_fderiv (by simp)).measurable
  apply supersolution_of_signed_layer hK hF hp hz hu hg he hvmeas hHmeas χ N
    (fun j => (hχ j).continuous.measurable) hNmeas
    (fun _ => .of_forall fun _ => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩)
    ((ae_restrict_mem hF).mono fun x hx => layer_limit hx.1.1) htest
    (integrable_flux hp hz.2.1 hHm hg hHmeas).integrableOn (integrable_mass hp hz.1 hvm hu hvmeas).integrableOn
  · intro j
    obtain ⟨C,hC⟩ := hNb j
    have hM : MemLp (fun x => v x • N j x) (ENNReal.ofReal p) volume := hvm.of_le_mul
      ((hvmeas.smul (hNmeas j)).aestronglyMeasurable) (.of_forall fun x => by
        rw [norm_smul,mul_comm C]; exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _))
    exact (integrable_flux hp hz.2.1 hM hg (hvmeas.smul (hNmeas j))).integrableOn.congr_fun
      (fun x _ => by simp [flux]; ring) hF
  · intro j
    filter_upwards [hSign,ae_restrict_mem hF] with x hx hxf
    refine ⟨by change 0≤D.halfTest 0 J u x; rw [halfTest,if_pos hxf.1.2]; exact hpos _,?_⟩
    rw [hN]
    have hh := flux_add_smul p (deriv (layer j) (D.X 0 x)) 0 (G x) (coeff D.independent 0) 0
    simp only [zero_smul,add_zero,zero_mul] at hh
    rw [hh]
    exact mul_nonpos_of_nonneg_of_nonpos (layer_rising _ _) hx

end Cell

end BlaschkeLebesgue.MixedBoundaryTests

end

section

open Set Function MeasureTheory Filter

open scoped ContDiff Topology ENNReal

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation

namespace BlaschkeLebesgue.DirectionalOrder

theorem weak_gradient_covariance {p : ℝ} (hp : 1 ≤ p) {K : Set Plane} (hK : IsCompact K)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (L : Plane ≃ₗᵢ[ℝ] Plane) (hU : ∀ᵐ x, u (L x) = u x) :
    ∀ᵐ x, (G (L x)).comp L.toContinuousLinearMap = G x := by
  have hq := ENNReal.one_le_ofReal.mpr hp
  have hintegral (f : Plane → ℝ) : (∫ x, f (L x)) = ∫ x, f x :=
    L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding f
  have hdir (n : Plane) : ∀ᵐ x, (G (L x)) (L n) = G x n := by
    apply ae_eq_of_integral_contDiff_smul_eq
    · exact (((ContinuousLinearMap.apply ℝ ℝ (L n)).comp_memLp' hz.2.1).comp_measurePreserving
        L.measurePreserving).locallyIntegrable hq
    · exact ((ContinuousLinearMap.apply ℝ ℝ n).comp_memLp' hz.2.1).locallyIntegrable hq
    intro ψ hψ hs
    let χ (x : Plane) := ψ (L.symm x)
    have hχ : ContDiff ℝ 1 χ := (hψ.of_le (by simp)).comp L.symm.contDiff
    have hχc : HasCompactSupport χ := hs.comp_homeomorph L.symm.toHomeomorph
    have hd (x : Plane) : fderiv ℝ χ (L x) (L n) = fderiv ℝ ψ x n := by
      have h := ((hψ.differentiable (by simp) (L.symm (L x))).hasFDerivAt.comp (L x)
        L.symm.toContinuousLinearMap.hasFDerivAt).fderiv
      change fderiv ℝ χ (L x) = _ at h
      rw [h]
      simp
    calc
      _ = ∫ y, χ y * (G y) (L n) := by
        rw [← hintegral (fun y => χ y * (G y) (L n))]
        simp [χ,smul_eq_mul]
      _ = -(∫ y, fderiv ℝ χ y (L n) * u y) := weak_integration_by_parts hp hK hz hχ hχc (L n)
      _ = -(∫ x, fderiv ℝ ψ x n * u x) := by
        rw [← hintegral (fun y => fderiv ℝ χ y (L n) * u y)]
        congr 1
        apply integral_congr_ae
        filter_upwards [hU] with x hx using by rw [hd,hx]
      _ = _ := (weak_integration_by_parts hp hK hz (hψ.of_le (by simp)) hs n).symm
  let b := PiLp.basisFun 2 ℝ (Fin 2)
  filter_upwards [ae_all_iff.2 (fun i => hdir (b i))] with x hx
  have h := b.ext (f₁ := ((G (L x)).comp L.toContinuousLinearMap).toLinearMap)
    (f₂ := (G x).toLinearMap) hx
  exact ContinuousLinearMap.ext fun z => LinearMap.congr_fun h z

end BlaschkeLebesgue.DirectionalOrder

end

section

open Set Filter Function MeasureTheory Topology Metric

open scoped RealInnerProductSpace NNReal ENNReal ContDiff

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.ComparisonCells BlaschkeLebesgue.LogEstimate

open BlaschkeLebesgue.Polarization BlaschkeLebesgue.Caps

namespace BlaschkeLebesgue.MixedBoundaryTests.Cell

variable {K : Set Plane} (D : Cell K)

theorem even_equation (hK : IsCompact K) {p : ℝ} (hp : 1<p) {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ}
    (hz : ZeroTraceTrial K p u G) (hu : Measurable u) (hg : Measurable G)
    (he : (∫ x, ‖G x‖^p)=firstEigenvalue K p*(∫ x, |u x|^p))
    {n : Plane} (hn : ‖n‖=1) (hnK : MapsTo (mirror n 0) K K)
    (hside : ∀ x, 0≤⟪n,x⟫ ↔ 0≤D.X 1 x) (hside' : ∀ x, 0<⟪n,x⟫ ↔ 0<D.X 1 x)
    (husym : ∀ᵐ x, u (mirror n 0 x)=u x)
    {J : ℝ×ℝ→ℝ} (hJ : ContDiff ℝ ∞ J) (hcJ : HasCompactSupport J) {δ : ℝ} (hδ : 0<δ)
    (hflat : ∀ a b, |b-a|≤δ → J (a,b)=0) :
    (∫ x in D.region 1, flux p (G x) (D.testGradient 1 J u G x)) =
      firstEigenvalue K p*(∫ x in D.region 1, mass p (u x) (D.halfTest 1 J u x)) := by
  let R := mirror n 0
  let L := (ℝ ∙ n)ᗮ.reflection
  have hRL (x : Plane) : R x=L x := by simp [R,mirror,L]
  have hcov := BlaschkeLebesgue.DirectionalOrder.weak_gradient_covariance hp.le hK hz L
    (by simpa only [←hRL] using husym)
  let F := D.region 1
  let v := D.halfTest 1 J u
  let H := D.testGradient 1 J u G
  let w := v ∘ evenFold n
  let A (x : Plane) := if ⟪n,x⟫<0 then reflectedG R H x else H x
  have hw : ZeroTraceTrial K p w A := D.weak_even_test hK hp.le hz hJ hcJ hδ hflat hn hnK (fun x => (hside x).mp)
  have hpos {x : Plane} (hx : x∈F) : 0<⟪n,x⟫ := (hside' _).mpr hx.1.1
  have hneg {x : Plane} (hx : 0<⟪n,x⟫) : ⟪n,R x⟫<0 := by rw [show R=mirror n 0 by rfl,mirror_coordinate hn]; linarith
  have hflip {x : Plane} (hx : ⟪n,x⟫<0) : 0<⟪n,R x⟫ := by rw [show R=mirror n 0 by rfl,mirror_coordinate hn]; linarith
  have hd : Disjoint F (R '' F) := disjoint_left.mpr fun x hx ⟨y,hy,hyx⟩ =>
    (hneg (hpos hy)).not_gt (hyx.symm ▸ hpos hx)
  have hF := (D.open_region 1).measurableSet
  have hnear {x : Plane} (c : 0<⟪n,x⟫) : w x=v x ∧ A x=H x :=
    ⟨congrArg v (evenFold_pos c.le),if_neg c.not_gt⟩
  have hfar {x : Plane} (c : ⟪n,x⟫<0) : w x=v (R x) ∧ A x=reflectedG R H x :=
    ⟨congrArg v (evenFold_neg hn c.le),if_pos c⟩
  have hvm := D.test_measurable 1 hu hJ.continuous
  have hHm : Measurable H := D.gradient_measurable 1 hu hg hJ
  have hwm : Measurable w := hvm.comp (evenFold_lipschitz n).choose_spec.continuous.measurable
  have hRm : Measurable (reflectedG R H) :=
    ((ContinuousLinearMap.compL ℝ Plane Plane ℝ).flip R.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap).continuous.measurable.comp
      (hHm.comp R.continuous.measurable)
  have hAm : Measurable A := Measurable.ite (mirror_halves hn 0).1 hRm hHm
  have hout := D.test_outside (zero_lt_one.trans hp) hK hz 1 (J := J) (hflat 0 0 (by simpa using hδ.le))
  have hret : ∀ᵐ x, x∉F → 0<⟪n,x⟫ → v x=0 ∧ H x=0 := by
    filter_upwards [hout] with x hx hxf hx0
    by_cases hdisk : x∈ball D.c 1
    · have hphase : ¬D.X 1 x<D.X 0 x := fun hh => hxf ⟨⟨(hside' _).mp hx0,hh⟩,hdisk⟩
      change ¬D.X 1 x<D.X (1-1) x at hphase
      simp only [v,H,halfTest,testGradient,if_neg hphase,and_self]
    · exact hx hdisk
  have hall : ∀ᵐ x, x∉F∪R '' F → w x=0 ∧ A x=0 := by
    filter_upwards [hret,(rigid_measurePreserving R).quasiMeasurePreserving.tendsto_ae.eventually hret,
      mirror_gap_conull hn 0] with x hx hy hnone hout'
    rcases lt_or_gt_of_ne hnone with h | h
    · have hRnot : R x∉F := fun hRF => hout' (Or.inr ⟨R x,hRF,mirror_involutive hn 0 x⟩)
      obtain ⟨h1,h2⟩ := hy hRnot (hflip h)
      rw [(hfar h).1,(hfar h).2,reflectedG,h1,h2]; simp
    · rw [(hnear h).1,(hnear h).2]
      exact hx (fun hF' => hout' (Or.inl hF')) h
  have hpair : ∀ᵐ x ∂volume.restrict F, u (R x)=u x ∧ w (R x)=w x ∧
      (G (R x)).comp R.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap=G x ∧
      (A (R x)).comp R.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap=A x := by
    filter_upwards [ae_restrict_mem hF,ae_restrict_of_ae husym,ae_restrict_of_ae hcov] with x hx hu' hg'
    have c := hpos hx
    refine ⟨hu',?_,?_,?_⟩
    · rw [(hfar (hneg c)).1,(hnear c).1,show R (R x)=x from mirror_involutive hn 0 x]
    · rw [hRL]; exact hg'
    · rw [(hfar (hneg c)).2,(hnear c).2,reflectedG,show R (R x)=x from mirror_involutive hn 0 x]
      ext y
      change H x (L (L y))=H x y
      rw [show L (L y)=y from Submodule.reflection_reflection _ _]
  have hh := weak_identity_of_even_extension hK R hF hd hp hz hw hu hwm hg hAm he
    (integrable_flux hp hz.2.1 hw.2.1 hg hAm) (integrable_mass hp hz.1 hw.1 hu hwm) hall hpair
  change (∫ x in F, flux p (G x) (A x))=_ at hh
  convert hh using 1
  · apply setIntegral_congr_fun hF
    exact fun _ hx => congrArg (flux p _) (hnear (hpos hx)).2.symm
  · congr 1
    apply setIntegral_congr_fun hF
    exact fun _ hx => congrArg (mass p _) (hnear (hpos hx)).1.symm

end BlaschkeLebesgue.MixedBoundaryTests.Cell

end

section

open Set Filter Function MeasureTheory Topology Metric

open scoped RealInnerProductSpace NNReal ENNReal ContDiff

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.ComparisonCells BlaschkeLebesgue.LogEstimate

open BlaschkeLebesgue.Polarization BlaschkeLebesgue.Caps

namespace BlaschkeLebesgue.MixedBoundaryTests

set_option maxHeartbeats 2000000 in
noncomputable def eps (j : ℕ) : ℝ := 1/(j+1:ℝ)

set_option maxHeartbeats 2000000 in
theorem eps_pos (j : ℕ) : 0<eps j := by dsimp [eps]; positivity

set_option maxHeartbeats 2000000 in
theorem eps_lim : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

set_option maxHeartbeats 2000000 in
private theorem clip_limit (t : ℝ) : Tendsto (fun j => clip (eps j) t) atTop (𝓝 (max 0 t)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ tendsto_const_nhds
    (fun j => (clip_bounds (eps_pos j) t).2.2) (fun j => (clip_bounds (eps_pos j) t).2.1)
  simpa only [mul_zero,sub_zero] using (eps_lim.const_mul 2).const_sub (max 0 t)

set_option maxHeartbeats 2000000 in
theorem rise_limit (t : ℝ) : ∀ᶠ j in atTop, rise (eps j) t = if 0<t then 1 else 0 := by
  by_cases ht : 0<t
  · filter_upwards [eps_lim.eventually_lt_const (half_pos ht)] with j hj
    rw [if_pos ht,rise,Real.smoothTransition.one_of_one_le ((one_le_div (eps_pos j)).mpr (by linarith))]
  · exact .of_forall fun j => by
      rw [if_neg ht,rise,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (by linarith [eps_pos j,le_of_not_gt ht]) (eps_pos j).le)]

set_option maxHeartbeats 2000000 in
theorem clip_comp_flat {P : ℝ×ℝ→ℝ} (hP : ContDiff ℝ ∞ P) (hc : HasCompactSupport P)
    (h0 : ∀ a, P (a,a)=0) {ε : ℝ} (hε : 0<ε) :
    ∃ δ>0, ∀ a b : ℝ, |b-a|≤δ → (clip ε ∘ P) (a,b)=0 := by
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hP (by simp)
  refine ⟨ε/(C+1),by positivity,fun a b h => clip_zero hε ?_⟩
  have hh := hC.dist_le_mul (a,b) (a,a)
  rw [h0,dist_zero_right,Prod.dist_eq,dist_self,Real.dist_eq,max_eq_right (abs_nonneg _)] at hh
  have hB := (le_div_iff₀ (show 0<(C:ℝ)+1 by positivity)).1 h
  exact (le_abs_self (P (a,b))).trans (hh.trans (by nlinarith [abs_nonneg (b-a)]))

set_option maxHeartbeats 2000000 in
private theorem flux_smul (p t : ℝ) (G H : Plane→L[ℝ]ℝ) : flux p G (t • H)=t*flux p G H := by
  simp [flux]; ring

namespace Cell

variable {K : Set Plane} (D : Cell K)

set_option maxHeartbeats 2000000 in
noncomputable def rawValue (P : ℝ×ℝ→ℝ) (u : Plane→ℝ) (x : Plane) : ℝ := P (u x,u (D.E x))

set_option maxHeartbeats 2000000 in
noncomputable def rawGradient (P : ℝ×ℝ→ℝ) (u : Plane→ℝ) (G : Plane→Plane→L[ℝ]ℝ) (x : Plane) : Plane→L[ℝ]ℝ :=
  fderiv ℝ P (u x,u (D.E x)) (1,0) • G x + fderiv ℝ P (u x,u (D.E x)) (0,1) • reflectedG D.E G x

set_option maxHeartbeats 2000000 in
theorem raw_meas {P : ℝ×ℝ→ℝ} (hP : ContDiff ℝ ∞ P) {u : Plane→ℝ} (hu : Measurable u)
    {G : Plane→Plane→L[ℝ]ℝ} (hg : Measurable G) : Measurable (D.rawValue P u) ∧ Measurable (D.rawGradient P u G) := by
  have hw := hu.prodMk (hu.comp D.E.continuous.measurable)
  have hd (a : ℝ×ℝ) := ((hP.continuous_fderiv (by simp)).clm_apply (continuous_const (y := a))).measurable.comp hw
  have hR : Measurable (reflectedG D.E G) :=
    ((ContinuousLinearMap.compL ℝ Plane Plane ℝ).flip D.E.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap).continuous.measurable.comp
      (hg.comp D.E.continuous.measurable)
  exact ⟨hP.continuous.measurable.comp hw,((hd (1,0)).smul hg).add ((hd (0,1)).smul hR)⟩

set_option maxHeartbeats 2000000 in
private theorem stationary {V : Type} [NormedAddCommGroup V] {p : ℝ} {g : Plane→V}
    (h : MemLp g (ENNReal.ofReal p) volume) : Strong p (fun _ => g) g :=
  ⟨fun _ => h,h,by simp⟩

set_option maxHeartbeats 2000000 in
private theorem raw_weight {p : ℝ} {P : ℝ×ℝ→ℝ} (hP : ContDiff ℝ ∞ P) (hcP : HasCompactSupport P)
    {z : Plane→ℝ×ℝ} (hz : AEStronglyMeasurable z volume) (w : ℝ×ℝ) {A : Plane→Plane→L[ℝ]ℝ}
    (hA : MemLp A (ENNReal.ofReal p) volume) :
    MemLp (fun x => fderiv ℝ P (z x) w • A x) (ENNReal.ofReal p) volume := by
  let α (v : ℝ×ℝ) := fderiv ℝ P v w
  have hw : Continuous α := (hP.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨B,hB⟩ := (hcP.fderiv_apply ℝ w).exists_bound_of_continuous hw
  apply hA.of_le_mul (c := B) ((hw.comp_aestronglyMeasurable hz).smul hA.1)
  exact .of_forall fun x => by
    change ‖α (z x) • A x‖ ≤ B * ‖A x‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)

set_option maxHeartbeats 2000000 in
private theorem raw_pair {p : ℝ} (hp : 1≤p) {u : Plane→ℝ} (hu : MemLp u (ENNReal.ofReal p) volume) :
    MemLp (fun x => (u x,u (D.E x))) (ENNReal.ofReal p) volume := by
  let z (x : Plane) : ℝ×ℝ := (u x,u (D.E x))
  have Z : Strong p (fun _ => z) z := (stationary hu).pair ((stationary hu).rigid D.E) hp
  exact Z.mem

set_option maxHeartbeats 2000000 in
private theorem raw_lip {p : ℝ} {P : ℝ×ℝ→ℝ} (hP : ContDiff ℝ ∞ P) (hcP : HasCompactSupport P)
    (h0 : P 0=0) {z : Plane→ℝ×ℝ} (hz : MemLp z (ENNReal.ofReal p) volume) :
    MemLp (fun x => P (z x)) (ENNReal.ofReal p) volume := by
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcP hP (by simp)
  exact ((stationary hz).lipschitz hC h0).mem

set_option maxHeartbeats 2000000 in
private theorem ref_mem {p : ℝ} {G : Plane→Plane→L[ℝ]ℝ} (h : MemLp G (ENNReal.ofReal p) volume) :
    MemLp (reflectedG D.E G) (ENNReal.ofReal p) volume :=
  (strong_reflectedG (e := D.E) (stationary h)).mem

set_option maxHeartbeats 2000000 in
theorem raw_mem {p : ℝ} (hp : 1≤p) {P : ℝ×ℝ→ℝ} (hP : ContDiff ℝ ∞ P) (hcP : HasCompactSupport P)
    (h0 : P 0=0) {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ}
    (hu : MemLp u (ENNReal.ofReal p) volume) (hg : MemLp G (ENNReal.ofReal p) volume) :
    MemLp (D.rawValue P u) (ENNReal.ofReal p) volume ∧ MemLp (D.rawGradient P u G) (ENNReal.ofReal p) volume := by
  let z (x : Plane) : ℝ×ℝ := (u x,u (D.E x))
  have hZ : MemLp z (ENNReal.ofReal p) volume := D.raw_pair hp hu
  let A (x : Plane) := fderiv ℝ P (z x) (1,0) • G x
  let B (x : Plane) := fderiv ℝ P (z x) (0,1) • reflectedG D.E G x
  have h1 : MemLp A (ENNReal.ofReal p) volume := raw_weight hP hcP hZ.1 (1,0) hg
  have h2 : MemLp B (ENNReal.ofReal p) volume := raw_weight hP hcP hZ.1 (0,1) (D.ref_mem hg)
  have hv := raw_lip (p := p) (P := P) (z := z) hP hcP h0 hZ
  have hab := MemLp.add (f := A) (g := B) h1 h2
  exact ⟨hv,hab⟩

set_option maxHeartbeats 2000000 in
theorem positive_integral_limits (i : Fin 2) {p : ℝ} (hp : 1<p) {P : ℝ×ℝ→ℝ} (hP : ContDiff ℝ ∞ P)
    (hcP : HasCompactSupport P) (h0 : P 0=0) {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ}
    (hu : Measurable u) (hg : Measurable G) (hum : MemLp u (ENNReal.ofReal p) volume)
    (hgm : MemLp G (ENNReal.ofReal p) volume) :
    let F := D.region i
    let S := {x | 0<D.rawValue P u x}
    let J := fun j => clip (eps j) ∘ P
    Tendsto (fun j => ∫ x in F, flux p (G x) (D.testGradient i (J j) u G x)) atTop
      (𝓝 (∫ x in F∩S, flux p (G x) (D.rawGradient P u G x))) ∧
    Tendsto (fun j => ∫ x in F, mass p (u x) (D.halfTest i (J j) u x)) atTop
      (𝓝 (∫ x in F∩S, mass p (u x) (D.rawValue P u x))) := by
  let F := D.region i
  let v := D.rawValue P u
  let H := D.rawGradient P u G
  let S := {x | 0<v x}
  let J (j : ℕ) := clip (eps j) ∘ P
  have hJs (j) : ContDiff ℝ ∞ (J j) := (smooth_clip _).comp hP
  have hF := (D.open_region i).measurableSet
  obtain ⟨hv,hH⟩ := D.raw_meas hP hu hg
  obtain ⟨hvm,hHm⟩ := D.raw_mem hp.le hP hcP h0 hum hgm
  have hS : MeasurableSet S := measurableSet_lt measurable_const hv
  have hfi := integrable_flux hp hgm hHm hg hH
  have hmi := integrable_mass hp hum hvm hu hv
  have hA (j) (x) (hx : x∈F) : D.testGradient i (J j) u G x=rise (eps j) (v x) • H x := by
    have hd := ((clip_deriv (eps j) (v x)).comp_hasFDerivAt (u x,u (D.E x))
      ((hP.differentiable (by simp) _).hasFDerivAt)).fderiv
    change fderiv ℝ (J j) (u x,u (D.E x))=rise (eps j) (v x) • fderiv ℝ P (u x,u (D.E x)) at hd
    simp only [testGradient,if_pos hx.1.2,hd,smul_apply,smul_eq_mul,H,rawGradient,
      smul_add,smul_smul]
  have hB (j) (x) (hx : x∈F) : D.halfTest i (J j) u x=clip (eps j) (v x) := if_pos hx.1.2
  have hEqA (j) : ∀ᵐ x ∂volume.restrict F,
      flux p (G x) (D.testGradient i (J j) u G x)=rise (eps j) (v x)*flux p (G x) (H x) :=
    (ae_restrict_mem hF).mono fun x hx => by rw [hA j x hx,flux_smul]
  have hEqB (j) : ∀ᵐ x ∂volume.restrict F, mass p (u x) (D.halfTest i (J j) u x)=
      mass p (u x) (clip (eps j) (v x)) := (ae_restrict_mem hF).mono fun x hx => by rw [hB j x hx]
  constructor
  · rw [←setIntegral_indicator hS]
    apply tendsto_integral_of_dominated_convergence (fun x => ‖flux p (G x) (H x)‖)
      (fun j => by
        have hj := D.gradient_measurable i hu hg (hJs j)
        apply Measurable.aestronglyMeasurable
        unfold flux; fun_prop) hfi.norm.integrableOn
    · intro j
      filter_upwards [hEqA j] with x hx
      rw [hx,norm_mul,rise,Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
    · filter_upwards [ae_restrict_mem hF] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [rise_limit (v x)] with j hj
      rw [hA _ _ hx,flux_smul,hj]
      by_cases ht : 0<v x <;> simp [S,ht,H]
  · rw [←setIntegral_indicator hS]
    apply tendsto_integral_of_dominated_convergence (fun x => ‖mass p (u x) (v x)‖)
      (fun j => (show Measurable (fun x => mass p (u x) (D.halfTest i (J j) u x)) from
        (hu.abs.pow_const _).mul (hu.mul (D.test_measurable i hu (hJs j).continuous))).aestronglyMeasurable) hmi.norm.integrableOn
    · intro j
      filter_upwards [hEqB j] with x hx
      have hb := clip_bounds (eps_pos j) (v x)
      rw [hx,mass,mass,norm_mul,norm_mul,norm_mul,norm_mul,Real.norm_of_nonneg hb.1]
      gcongr
      exact hb.2.1.trans (max_le (abs_nonneg _) (le_abs_self _))
    · filter_upwards [ae_restrict_mem hF] with x hx
      simp_rw [hB _ _ hx,mass]
      have h := ((clip_limit (v x)).const_mul (u x)).const_mul (|u x|^(p-2))
      by_cases ht : 0<v x
      · simpa only [S,indicator_of_mem (show x∈S from ht),max_eq_right ht.le,mass] using h
      · simpa only [S,indicator_of_notMem (show x∉S from ht),max_eq_left (le_of_not_gt ht),mul_zero] using h

end Cell

end BlaschkeLebesgue.MixedBoundaryTests

end

section

open Set Filter Function MeasureTheory Topology Metric

open scoped RealInnerProductSpace NNReal ENNReal ContDiff

open OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.ComparisonCells BlaschkeLebesgue.LogEstimate

open BlaschkeLebesgue.Polarization BlaschkeLebesgue.Caps BlaschkeLebesgue.CircleReflection

open BlaschkeLebesgue.CircularHexagons BlaschkeLebesgue.CircularSectors

namespace BlaschkeLebesgue.MixedBoundaryTests.Cell

variable {K : Set Plane} (D : Cell K)

theorem signed_positive (hK : IsCompact K) {p : ℝ} (hp : 1<p) {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ}
    (hz : ZeroTraceTrial K p u G) (hu : Measurable u) (hg : Measurable G)
    (he : (∫ x, ‖G x‖^p)=firstEigenvalue K p*(∫ x, |u x|^p))
    (hSign : ∀ᵐ x ∂volume.restrict (D.region 0), flux p (G x) (coeff D.independent 0) ≤ 0)
    {P : ℝ×ℝ→ℝ} (hP : ContDiff ℝ ∞ P) (hcP : HasCompactSupport P) (hdiag : ∀ a, P (a,a)=0) :
    let A := D.region 0 ∩ {x | 0<D.rawValue P u x}
    firstEigenvalue K p * (∫ x in A, mass p (u x) (D.rawValue P u x)) ≤
      ∫ x in A, flux p (G x) (D.rawGradient P u G x) := by
  obtain ⟨hf,hm⟩ := D.positive_integral_limits 0 hp hP hcP (hdiag 0) hu hg hz.1 hz.2.1
  apply le_of_tendsto_of_tendsto (hm.const_mul (firstEigenvalue K p)) hf (.of_forall fun j => ?_)
  obtain ⟨δ,hδ,hflat⟩ := clip_comp_flat hP hcP hdiag (eps_pos j)
  exact D.signed_equation hK hp hz hu hg he hSign ((smooth_clip _).comp hP)
    (hcP.comp_left (clip_zero (eps_pos j) (eps_pos j).le)) hδ hflat (fun x => (clip_bounds (eps_pos j) (P x)).1)

theorem even_positive (hK : IsCompact K) {p : ℝ} (hp : 1<p) {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ}
    (hz : ZeroTraceTrial K p u G) (hu : Measurable u) (hg : Measurable G)
    (he : (∫ x, ‖G x‖^p)=firstEigenvalue K p*(∫ x, |u x|^p))
    {n : Plane} (hn : ‖n‖=1) (hnK : MapsTo (mirror n 0) K K)
    (hside : ∀ x, 0≤⟪n,x⟫ ↔ 0≤D.X 1 x) (hside' : ∀ x, 0<⟪n,x⟫ ↔ 0<D.X 1 x)
    (husym : ∀ᵐ x, u (mirror n 0 x)=u x)
    {P : ℝ×ℝ→ℝ} (hP : ContDiff ℝ ∞ P) (hcP : HasCompactSupport P) (hdiag : ∀ a, P (a,a)=0) :
    let A := D.region 1 ∩ {x | 0<D.rawValue P u x}
    (∫ x in A, flux p (G x) (D.rawGradient P u G x)) =
      firstEigenvalue K p * ∫ x in A, mass p (u x) (D.rawValue P u x) := by
  obtain ⟨hf,hm⟩ := D.positive_integral_limits 1 hp hP hcP (hdiag 0) hu hg hz.1 hz.2.1
  apply tendsto_nhds_unique hf
  apply (hm.const_mul (firstEigenvalue K p)).congr
  intro j
  obtain ⟨δ,hδ,hflat⟩ := clip_comp_flat hP hcP hdiag (eps_pos j)
  exact (D.even_equation hK hp hz hu hg he hn hnK hside hside' husym ((smooth_clip _).comp hP)
    (hcP.comp_left (clip_zero (eps_pos j) (eps_pos j).le)) hδ hflat).symm

noncomputable def swappedGradient (P : ℝ×ℝ→ℝ) (u : Plane→ℝ) (G : Plane→Plane→L[ℝ]ℝ) (x : Plane) :
    Plane→L[ℝ]ℝ := (fderiv ℝ P (u (D.E x),u x) (1,0)) • reflectedG D.E G x +
      (fderiv ℝ P (u (D.E x),u x) (0,1)) • G x

theorem pull_gradient (P : ℝ×ℝ→ℝ) (u : Plane→ℝ) (G : Plane→Plane→L[ℝ]ℝ) (x : Plane) :
    reflectedG D.E (D.rawGradient P u G) x = D.swappedGradient P u G x := by
  let L := (ℝ ∙ (D.b-D.a))ᗮ.reflection
  ext z
  change (fderiv ℝ P (u (D.E x),u (D.E (D.E x))) (1,0))*(G (D.E x) (L z))+
    (fderiv ℝ P (u (D.E x),u (D.E (D.E x))) (0,1))*(G (D.E (D.E x)) (L (L z)))=_
  rw [show D.E (D.E x)=x from bisect_involutive _ _ _,show L (L z)=z from Submodule.reflection_reflection _ _]
  rfl

theorem even_positive_reflected (hK : IsCompact K) {p : ℝ} (hp : 1<p) {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ}
    (hz : ZeroTraceTrial K p u G) (hu : Measurable u) (hg : Measurable G)
    (he : (∫ x, ‖G x‖^p)=firstEigenvalue K p*(∫ x, |u x|^p))
    {n : Plane} (hn : ‖n‖=1) (hnK : MapsTo (mirror n 0) K K)
    (hside : ∀ x, 0≤⟪n,x⟫ ↔ 0≤D.X 1 x) (hside' : ∀ x, 0<⟪n,x⟫ ↔ 0<D.X 1 x)
    (husym : ∀ᵐ x, u (mirror n 0 x)=u x)
    {P : ℝ×ℝ→ℝ} (hP : ContDiff ℝ ∞ P) (hcP : HasCompactSupport P) (hdiag : ∀ a, P (a,a)=0) :
    let v := u ∘ D.E
    let A := D.region 0 ∩ {x | 0<P (v x,u x)}
    (∫ x in A, flux p (reflectedG D.E G x) (D.swappedGradient P u G x)) =
      firstEigenvalue K p * ∫ x in A, mass p (v x) (P (v x,u x)) := by
  let A := D.region 0 ∩ {x | 0<P (u (D.E x),u x)}
  have h := D.even_positive hK hp hz hu hg he hn hnK hside hside' husym hP hcP hdiag
  have hE : D.E '' A = D.region 1 ∩ {x | 0<D.rawValue P u x} := by
    ext x
    obtain ⟨y,rfl⟩ := D.E.surjective x
    simp only [mem_image,D.E.injective.eq_iff,exists_eq_right,mem_inter_iff,mem_ofPred_eq]
    have hr : D.E y∈D.region 1 ↔ y∈D.region 0 := D.reflected_region 0 y
    rw [hr,rawValue,show D.E (D.E y)=y from bisect_involutive _ _ _]
    rfl
  dsimp only at h ⊢
  rw [←hE,(rigid_measurePreserving D.E).setIntegral_image_emb D.E.toHomeomorph.measurableEmbedding,
    (rigid_measurePreserving D.E).setIntegral_image_emb D.E.toHomeomorph.measurableEmbedding] at h
  have hQ (x : Plane) : flux p (reflectedG D.E G x) (D.swappedGradient P u G x) =
      flux p (G (D.E x)) (D.rawGradient P u G (D.E x)) := by
    rw [←D.pull_gradient]; exact rigid_flux _ _ _ _
  simpa only [hQ,comp_apply,rawValue,show ∀ x, D.E (D.E x)=x from bisect_involutive _ _] using h

theorem actual_normal_sign {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r≤1/2)
    {u : Fin 3→Plane} (hu : IsEquilateralFrame u) (i : Side) {G : Plane→Plane→L[ℝ]ℝ} (p : ℝ)
    (hdir : ∀ n : Plane, ‖n‖=1 → MapsTo (mirror n 0) (circularHexagon r u) (circularHexagon r u) →
      ∀ᵐ x, 0<⟪n,x⟫ → G x n≤0) :
    let D := actualCell hlo hhi hu i
    ∀ᵐ x ∂volume.restrict (D.region 0), flux p (G x) (coeff D.independent 0)≤0 := by
  let D := actualCell hlo hhi hu i
  obtain ⟨n,m,hn,hm,hnK,hmK,_,_,hside,s,t,hs,ht,hN⟩ := actual_cell_normals hlo hhi hu i
  have H : ∀ᵐ x, x∈D.region 0 → flux p (G x) (coeff D.independent 0)≤0 := by
    filter_upwards [hdir n hn hnK,hdir m hm hmK,mirror_gap_conull hn 0,mirror_gap_conull hm 0] with x hx hy hxn hxm hF
    have hc : x∈chordCone D.q D.a D.b ∩ ball D.c 1 := ⟨⟨_,_,hF.1.1.le,hF.1.1.le.trans hF.1.2.le,
      coord_expansion D.independent x⟩,hF.2⟩
    obtain ⟨hx1,hx2⟩ := hside x hc
    have h1 := hx (lt_of_le_of_ne hx1 hxn.symm)
    have h2 := hy (lt_of_le_of_ne hx2 hxm.symm)
    unfold flux
    rw [hN,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    have hn' : ⟪(InnerProductSpace.toDual ℝ Plane).symm (G x),n⟫=G x n :=
      InnerProductSpace.toDual_symm_apply
    have hm' : ⟪(InnerProductSpace.toDual ℝ Plane).symm (G x),m⟫=G x m :=
      InnerProductSpace.toDual_symm_apply
    rw [hn',hm']
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (norm_nonneg _) _)
      (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs h1) (mul_nonpos_of_nonneg_of_nonpos ht h2))
  exact (ae_restrict_iff' (D.open_region 0).measurableSet).mpr H

end BlaschkeLebesgue.MixedBoundaryTests.Cell

end

section

open Set Filter Function Metric Topology

open scoped ContDiff

open BlaschkeLebesgue.LogRegularization

namespace BlaschkeLebesgue.PiconeRange

private noncomputable def bump (M : ℝ) : ContDiffBump (0:ℝ) :=
  ⟨|M|+1,|M|+2,by positivity,by linarith⟩

private noncomputable def χ (M : ℝ) (z : ℝ×ℝ) := bump M z.1*bump M z.2

private theorem χc (M : ℝ) : HasCompactSupport (χ M) := by
  have h := (bump M).hasCompactSupport
  apply (h.prod h).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
  rintro ⟨a,b⟩ hab
  change bump M a*bump M b≠0 at hab
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul hab),subset_tsupport _ (right_ne_zero_of_mul hab)⟩

private lemma χ_one {M a b : ℝ} (ha : a ∈ Icc 0 M) (hb : b ∈ Icc 0 M) :
    χ M =ᶠ[𝓝 (a,b)] fun _ => 1 := by
  have hball {t : ℝ} (ht : t∈Icc 0 M) : t∈ball 0 (bump M).rIn := by
    change dist t 0 < |M|+1
    rw [dist_zero_right,Real.norm_of_nonneg ht.1]
    linarith [ht.2,le_abs_self M]
  have h1 := (continuous_fst.tendsto (a,b)).eventually ((bump M).eventuallyEq_one_of_mem_ball (hball ha))
  have h2 := (continuous_snd.tendsto (a,b)).eventually ((bump M).eventuallyEq_one_of_mem_ball (hball hb))
  filter_upwards [h1,h2] with z hz1 hz2
  exact (congrArg₂ (·*·) hz1 hz2).trans (one_mul _)

private noncomputable def raw (p ε : ℝ) (z : ℝ×ℝ) :=
  (floorShift ε z.2)^p*(floorShift ε z.1)^(1-p)-floorShift ε z.1

noncomputable def upper (p ε M : ℝ) (z : ℝ×ℝ) := χ M z*raw p ε z

noncomputable def lower (p ε M : ℝ) (z : ℝ×ℝ) := -upper p ε M z

theorem upper_smooth (p M : ℝ) {ε : ℝ} (hε : 0<ε) : ContDiff ℝ ∞ (upper p ε M) := by
  have hne (z : ℝ) := (lt_of_lt_of_le (half_pos hε) (floorShift_bound hε z)).ne'
  apply (((bump M).contDiff.comp contDiff_fst).mul ((bump M).contDiff.comp contDiff_snd)).mul
  exact ((((floorShift_smooth ε).rpow_const_of_ne hne).comp contDiff_snd).mul
    (((floorShift_smooth ε).rpow_const_of_ne hne).comp contDiff_fst)).sub ((floorShift_smooth ε).comp contDiff_fst)

theorem lower_smooth (p M : ℝ) {ε : ℝ} (hε : 0<ε) : ContDiff ℝ ∞ (lower p ε M) :=
  (upper_smooth p M hε).neg

theorem upper_compact (p ε M : ℝ) : HasCompactSupport (upper p ε M) := (χc M).mul_right

theorem lower_compact (p ε M : ℝ) : HasCompactSupport (lower p ε M) := (upper_compact p ε M).neg

theorem upper_diag (p M : ℝ) {ε : ℝ} (hε : 0<ε) (t : ℝ) : upper p ε M (t,t)=0 := by
  have hpos := lt_of_lt_of_le (half_pos hε) (floorShift_bound hε t)
  simp only [upper,raw,←Real.rpow_add hpos,add_sub_cancel,Real.rpow_one,sub_self,mul_zero]

theorem lower_diag (p M : ℝ) {ε : ℝ} (hε : 0<ε) (t : ℝ) : lower p ε M (t,t)=0 := by
  simp only [lower,upper_diag p M hε,neg_zero]

private theorem upper_loc {M a b : ℝ} (p ε : ℝ) (ha : a∈Icc 0 M) (hb : b∈Icc 0 M) :
    upper p ε M =ᶠ[𝓝 (a,b)] raw p ε := by
  filter_upwards [χ_one ha hb] with z hz
  change χ M z*raw p ε z=raw p ε z
  rw [hz,one_mul]

theorem upper_value {p ε M a b : ℝ} (hε : 0<ε) (ha : a∈Icc 0 M) (hb : b∈Icc 0 M) :
    upper p ε M (a,b)=(b+ε)^p*(a+ε)^(1-p)-(a+ε) := by
  rw [(upper_loc p ε ha hb).eq_of_nhds,raw,floorShift_eq hε ha.1,floorShift_eq hε hb.1]

theorem lower_value {p ε M a b : ℝ} (hε : 0<ε) (ha : a∈Icc 0 M) (hb : b∈Icc 0 M) :
    lower p ε M (a,b)=(a+ε)-(b+ε)^p*(a+ε)^(1-p) := by
  rw [lower,upper_value hε ha hb]; ring

private lemma value_sign {a b p : ℝ} (ha : 0<a) (hb : 0<b) (hp : 0<p) :
    (0<b^p*a^(1-p)-a ↔ a<b) ∧ (0<a-b^p*a^(1-p) ↔ b<a) := by
  have he : a=a^p*a^(1-p) := by rw [←Real.rpow_add ha,show p+(1-p)=1 by ring,Real.rpow_one]
  have hB : 0<a^(1-p) := Real.rpow_pos_of_pos ha _
  constructor
  · rw [sub_pos]; nth_rw 1 [he]
    rw [mul_lt_mul_iff_left₀ hB,Real.rpow_lt_rpow_iff ha.le hb.le hp]
  · rw [sub_pos]; nth_rw 2 [he]
    rw [mul_lt_mul_iff_left₀ hB,Real.rpow_lt_rpow_iff hb.le ha.le hp]

theorem upper_pos_iff {p ε M a b : ℝ} (hp : 0<p) (hε : 0<ε) (ha : a∈Icc 0 M) (hb : b∈Icc 0 M) :
    0<upper p ε M (a,b) ↔ a<b := by
  rw [upper_value hε ha hb,(value_sign (add_pos_of_nonneg_of_pos ha.1 hε) (add_pos_of_nonneg_of_pos hb.1 hε) hp).1,
    add_lt_add_iff_right]

theorem lower_pos_iff {p ε M a b : ℝ} (hp : 0<p) (hε : 0<ε) (ha : a∈Icc 0 M) (hb : b∈Icc 0 M) :
    0<lower p ε M (a,b) ↔ b<a := by
  rw [lower_value hε ha hb,(value_sign (add_pos_of_nonneg_of_pos ha.1 hε) (add_pos_of_nonneg_of_pos hb.1 hε) hp).2,
    add_lt_add_iff_right]

theorem upper_deriv {p ε M a b : ℝ} (hε : 0<ε) (ha : a∈Icc 0 M) (hb : b∈Icc 0 M) (w : ℝ×ℝ) :
    fderiv ℝ (upper p ε M) (a,b) w =
      ((1-p)*((b+ε)/(a+ε))^p-1)*w.1 + (p*((b+ε)/(a+ε))^(p-1))*w.2 := by
  let z := (a,b)
  have hs := (floorShift_deriv_nonnegative hε ha.1).comp_hasFDerivAt z (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have ht := (floorShift_deriv_nonnegative hε hb.1).comp_hasFDerivAt z (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have ha0 := add_pos_of_nonneg_of_pos ha.1 hε
  have hb0 := add_pos_of_nonneg_of_pos hb.1 hε
  have hs0 : 0<floorShift ε a := (floorShift_eq hε ha.1) ▸ ha0
  have ht0 : 0<floorShift ε b := (floorShift_eq hε hb.1) ▸ hb0
  have hd1 := (Real.hasDerivAt_rpow_const (x := floorShift ε a) (p := 1-p) (Or.inl hs0.ne')).comp_hasFDerivAt z hs
  have hd2 := (Real.hasDerivAt_rpow_const (x := floorShift ε b) (p := p) (Or.inl ht0.ne')).comp_hasFDerivAt z ht
  have e := ((hd2.fun_mul hd1).fun_sub hs).fderiv
  rw [(upper_loc p ε ha hb).fderiv_eq]
  change fderiv ℝ (raw p ε) z w=_
  change fderiv ℝ (raw p ε) z=_ at e
  rw [e]
  have fst (v : ℝ×ℝ) : (ContinuousLinearMap.fst ℝ ℝ ℝ) v=v.1 := rfl
  have snd (v : ℝ×ℝ) : (ContinuousLinearMap.snd ℝ ℝ ℝ) v=v.2 := rfl
  simp only [Function.comp_apply,z,one_smul,sub_apply,add_apply,
    smul_apply,smul_eq_mul,fst,snd,
    floorShift_eq hε ha.1,floorShift_eq hε hb.1]
  rw [show 1-p-1 = -p by ring,show 1-p = -(p-1) by ring,Real.rpow_neg ha0.le,Real.rpow_neg ha0.le,
    Real.div_rpow hb0.le ha0.le,Real.div_rpow hb0.le ha0.le]
  ring

theorem lower_deriv {p ε M a b : ℝ} (hε : 0<ε) (ha : a∈Icc 0 M) (hb : b∈Icc 0 M) (w : ℝ×ℝ) :
    fderiv ℝ (lower p ε M) (a,b) w =
      -(((1-p)*((b+ε)/(a+ε))^p-1)*w.1 + (p*((b+ε)/(a+ε))^(p-1))*w.2) := by
  change fderiv ℝ (-(upper p ε M)) (a,b) w=_
  rw [fderiv_neg,neg_apply,upper_deriv hε ha hb]

end BlaschkeLebesgue.PiconeRange

end

section

open Filter Set MeasureTheory Topology

open scoped RealInnerProductSpace

namespace BlaschkeLebesgue.HexagonComparison

noncomputable def remainder {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p t : ℝ) (a b : E) : ℝ :=
  ‖a‖ ^ p + (p-1) * t ^ p * ‖b‖ ^ p - p*t^(p-1)*‖b‖^(p-2)*⟪b,a⟫

noncomputable def massDefect (p e u v : ℝ) : ℝ :=
  ((v+e)^p - (u+e)^p) * ((v/(v+e))^(p-1) - (u/(u+e))^(p-1))

private theorem massDefect_bound {p e u v M : ℝ} (hp : 1 < p)
    (he : 0 < e) (he' : e ≤ 1) (hu : 0 < u) (hv : 0 < v)
    (hu' : u ≤ M) (hv' : v ≤ M) :
    |massDefect p e u v| ≤ (M+1)^p := by
  have hp' : 0 ≤ p := by linarith
  have aux (x : ℝ) (hx : 0 < x) (hM : x ≤ M) :
      0 ≤ (x+e)^p ∧ (x+e)^p ≤ (M+1)^p ∧
      0 ≤ (x/(x+e))^(p-1) ∧ (x/(x+e))^(p-1) ≤ 1 := by
    refine ⟨by positivity, Real.rpow_le_rpow (by positivity) (by linarith) hp', by positivity, ?_⟩
    exact Real.rpow_le_one (by positivity) ((div_le_one (by positivity)).2 (by linarith)) (by linarith)
  obtain ⟨hu0, hu1, hu2, hu3⟩ := aux u hu hu'
  obtain ⟨hv0, hv1, hv2, hv3⟩ := aux v hv hv'
  rw [massDefect, abs_mul]
  calc
    _ ≤ (M+1)^p * 1 := mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (by linarith)
    _ = _ := mul_one _

private theorem massDefect_tendsto {p u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => massDefect p (e n) u v) atTop (𝓝 0) := by
  have hU : Tendsto (fun n => u+e n) atTop (𝓝 u) := by simpa using he.const_add u
  have hV : Tendsto (fun n => v+e n) atTop (𝓝 v) := by simpa using he.const_add v
  have hrU := (tendsto_const_nhds (x := u)).div hU hu.ne'
  have hrV := (tendsto_const_nhds (x := v)).div hV hv.ne'
  have h := ((hV.rpow_const (p := p) (Or.inl hv.ne')).sub
    (hU.rpow_const (p := p) (Or.inl hu.ne'))).mul
    ((hrV.rpow_const (p := p-1) (Or.inl (div_ne_zero hv.ne' hv.ne'))).sub
      (hrU.rpow_const (p := p-1) (Or.inl (div_ne_zero hu.ne' hu.ne'))))
  simpa [massDefect, hu.ne', hv.ne'] using h

private theorem continuous_remainder {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℝ) (a b : E) {t : ℝ} (ht : 0 < t) : ContinuousAt (fun s => remainder p s a b) t := by
  unfold remainder
  have h (q : ℝ) : ContinuousAt (fun s : ℝ => s ^ q) t :=
    continuousAt_id.rpow_const (Or.inl ht.ne')
  exact (continuousAt_const.add ((continuousAt_const.mul (h p)).mul continuousAt_const)).sub
    (((continuousAt_const.mul (h (p-1))).mul continuousAt_const).mul continuousAt_const)

theorem ae_proportional_of_mixed_tests {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure X) [IsFiniteMeasure μ] {u v : X → ℝ} (gu gv : X → E) {p M eig : ℝ}
    (hp : 1 < p) (hum : AEMeasurable u μ) (hvm : AEMeasurable v μ)
    (hpos : ∀ᵐ x ∂μ, 0 < u x ∧ 0 < v x ∧ u x ≤ M ∧ v x ≤ M)
    (hInt : ∀ e : ℝ, 0 < e →
      Integrable (fun x => remainder p ((v x+e)/(u x+e)) (gv x) (gu x) +
        remainder p ((u x+e)/(v x+e)) (gu x) (gv x)) μ)
    (hweak : ∀ e : ℝ, 0 < e →
      (∫ x, remainder p ((v x+e)/(u x+e)) (gv x) (gu x) +
        remainder p ((u x+e)/(v x+e)) (gu x) (gv x) ∂μ)
        ≤ eig * ∫ x, massDefect p e (u x) (v x) ∂μ) :
    ∀ᵐ x ∂μ, gv x = (v x / u x) • gu x := by
  let e (n : ℕ) := (1/2:ℝ)^n
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have he1 (n : ℕ) : e n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have he0 : Tendsto e atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let R (ε : ℝ) (x : X) := remainder p ((v x+ε)/(u x+ε)) (gv x) (gu x) +
    remainder p ((u x+ε)/(v x+ε)) (gu x) (gv x)
  have hR (ε : ℝ) (hε : 0 ≤ ε) : ∀ᵐ x ∂μ, 0 ≤ R ε x := by
    filter_upwards [hpos] with x hx
    obtain ⟨hu,hv,-,-⟩ := hx
    exact add_nonneg (picone_remainder hp (div_pos (by positivity) (by positivity)) _ _).1
      (picone_remainder hp (div_pos (by positivity) (by positivity)) _ _).1
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => min (R (e n) x) 1) atTop (𝓝 (min (R 0 x) 1)) := by
    filter_upwards [hpos] with x hx
    obtain ⟨hu,hv,-,-⟩ := hx
    have hU := he0.const_add (u x)
    have hV := he0.const_add (v x)
    have hr := (continuous_remainder p (gv x) (gu x) (div_pos (by positivity : 0 < v x+0)
      (by positivity : 0 < u x+0))).tendsto.comp (hV.div hU (by positivity))
    have hs := (continuous_remainder p (gu x) (gv x) (div_pos (by positivity : 0 < u x+0)
      (by positivity : 0 < v x+0))).tendsto.comp (hU.div hV (by positivity))
    exact (hr.add hs).min tendsto_const_nhds
  have hbound (ε : ℝ) (hε : 0 ≤ ε) : ∀ᵐ x ∂μ, ‖min (R ε x) 1‖ ≤ (1:ℝ) := by
    filter_upwards [hR ε hε] with x hx
    rw [Real.norm_of_nonneg (le_min hx zero_le_one)]
    exact min_le_right _ _
  have hcap (n : ℕ) : Integrable (fun x => min (R (e n) x) 1) μ :=
    (integrable_const (1:ℝ)).mono'
      (((hInt _ (he n)).aemeasurable.min aemeasurable_const).aestronglyMeasurable) (hbound _ (he n).le)
  have hc := tendsto_integral_of_dominated_convergence _ (fun n => (hcap n).aestronglyMeasurable)
    (integrable_const (1:ℝ)) (fun n => hbound _ (he n).le) hlim
  have hd : Tendsto (fun n => ∫ x, massDefect p (e n) (u x) (v x) ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero X ℝ (μ := μ)]
    apply tendsto_integral_of_dominated_convergence (fun _ => (M+1)^p)
    · intro n
      unfold massDefect
      exact (by fun_prop : AEMeasurable _ μ).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      filter_upwards [hpos] with x hx
      exact massDefect_bound hp (he n) (he1 n) hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
    · filter_upwards [hpos] with x hx using massDefect_tendsto hx.1 hx.2.1 he0
  have hz : (∫ x, min (R 0 x) 1 ∂μ) ≤ 0 := by
    have hb := hd.const_mul eig
    rw [mul_zero] at hb
    refine le_of_tendsto_of_tendsto hc hb (Eventually.of_forall fun n => ?_)
    exact (integral_mono (hcap n) (hInt _ (he n)) (fun x => min_le_left _ _)).trans (hweak _ (he n))
  have hi : Integrable (fun x => min (R 0 x) 1) μ :=
    (integrable_const (1:ℝ)).mono' (aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hcap n).aestronglyMeasurable) hlim) (hbound _ le_rfl)
  have hn : 0 ≤ᵐ[μ] (fun x => min (R 0 x) 1) := by
    filter_upwards [hR 0 le_rfl] with x hx using le_min hx zero_le_one
  have heq := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp
    (le_antisymm hz (integral_nonneg_of_ae hn))
  filter_upwards [heq,hpos] with x hx hposx
  obtain ⟨hu,hv,-,-⟩ := hposx
  have h1 := picone_remainder hp (div_pos hv hu) (gv x) (gu x)
  have h2 := picone_remainder hp (div_pos hu hv) (gu x) (gv x)
  apply h1.2.mp
  change min (R 0 x) 1 = 0 at hx
  simp only [R, remainder, add_zero] at hx
  rcases min_cases _ (1:ℝ) with hl | hr
  · rw [hl.1] at hx
    linarith [h1.1, h2.1]
  · rw [hr.1] at hx
    norm_num at hx

noncomputable def weakFluxDiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p s t : ℝ) (a b : E) : ℝ :=
    ⟪‖b‖^(p-2) • b, b - ((p*s^(p-1)) • a - ((p-1)*s^p) • b)⟫ -
    ⟪‖a‖^(p-2) • a, ((p*t^(p-1)) • b - ((p-1)*t^p) • a) - a⟫

noncomputable def lowerTest (p e : ℝ) {E : Type*} (u v : E → ℝ) (x : E) : ℝ :=
  (v x + e) - (u x + e)^p * (v x + e)^(1-p)

noncomputable def upperTest (p e : ℝ) {E : Type*} (u v : E → ℝ) (x : E) : ℝ :=
  (v x + e)^p * (u x + e)^(1-p) - (u x + e)

theorem mass_tests_eq_defect {E : Type*} {u v : E → ℝ} {x : E} {p e : ℝ}
    (hu : 0 < u x) (hv : 0 < v x) (he : 0 < e) :
    (v x)^(p-1) * lowerTest p e u v x - (u x)^(p-1) * upperTest p e u v x =
      massDefect p e (u x) (v x) := by
  have hU : 0 < u x+e := by positivity
  have hV : 0 < v x+e := by positivity
  have hpow (w : ℝ) (hw : 0 < w) : w^p = w^(p-1)*w := by
    rw [← Real.rpow_add_one hw.ne', sub_add_cancel]
  have hinv (w : ℝ) (hw : 0 < w) : w^(1-p) = (w^(p-1))⁻¹ := by
    rw [show 1-p = -(p-1) by ring, Real.rpow_neg hw.le]
  unfold lowerTest upperTest massDefect
  rw [Real.div_rpow hv.le hV.le, Real.div_rpow hu.le hU.le, hpow _ hU, hpow _ hV,
    hinv _ hU, hinv _ hV]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hU (p-1)), ne_of_gt (Real.rpow_pos_of_pos hV (p-1))]

theorem weakFluxDiff_eq_remainders {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ} (hp : 1 < p) (s t : ℝ) (a b : E) :
    weakFluxDiff p s t a b =
    remainder p t b a + remainder p s a b := by
  unfold weakFluxDiff
  have norm_pow (w : E) : ‖w‖^(p-2) * ‖w‖^2 = ‖w‖^p := by
    by_cases hw : w = 0
    · simp [hw, Real.zero_rpow (by linarith : p ≠ 0)]
    · rw [← Real.rpow_add_natCast (norm_ne_zero_iff.mpr hw), Nat.cast_ofNat, sub_add_cancel]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq,
    remainder]
  linear_combination (1+(p-1)*s^p) * norm_pow b + (1+(p-1)*t^p) * norm_pow a

end BlaschkeLebesgue.HexagonComparison

end

section

open Set

open scoped RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.HexagonComparison BlaschkeLebesgue.MixedBoundaryTests

namespace BlaschkeLebesgue.PiconeRange

theorem flux_bridge {p ε M u v : ℝ} (hε : 0<ε) (hu : u∈Icc 0 M) (hv : v∈Icc 0 M)
    (G H : Plane →L[ℝ] ℝ) :
    flux p H (fderiv ℝ (lower p ε M) (v,u) (1,0) • H + fderiv ℝ (lower p ε M) (v,u) (0,1) • G) -
    flux p G (fderiv ℝ (upper p ε M) (u,v) (1,0) • G + fderiv ℝ (upper p ε M) (u,v) (0,1) • H) =
    weakFluxDiff p ((u+ε)/(v+ε)) ((v+ε)/(u+ε))
      ((InnerProductSpace.toDual ℝ Plane).symm G) ((InnerProductSpace.toDual ℝ Plane).symm H) := by
  rw [lower_deriv hε hv hu,lower_deriv hε hv hu,upper_deriv hε hu hv,upper_deriv hε hu hv]
  simp only [flux,weakFluxDiff,mul_zero,mul_one,zero_add,add_zero,map_add,map_smul,
    real_inner_smul_left,real_inner_smul_right,inner_add_right,inner_sub_right,LinearIsometryEquiv.norm_map]
  ring

theorem mass_bridge {p ε M u v : ℝ} (hε : 0<ε) (hu : 0<u) (hv : 0<v) (huM : u≤M) (hvM : v≤M) :
    mass p v (lower p ε M (v,u))-mass p u (upper p ε M (u,v)) = massDefect p ε u v := by
  have hm (t s : ℝ) (ht : 0<t) : mass p t s=t^(p-1)*s := by
    rw [mass,abs_of_nonneg ht.le,←mul_assoc,←Real.rpow_add_one ht.ne',show p-2+1=p-1 by ring]
  rw [hm _ _ hv,hm _ _ hu,lower_value hε ⟨hv.le,hvM⟩ ⟨hu.le,huM⟩,
    upper_value hε ⟨hu.le,huM⟩ ⟨hv.le,hvM⟩]
  exact mass_tests_eq_defect (u := fun _ : Unit => u) (v := fun _ => v) (x := ()) hu hv hε

end BlaschkeLebesgue.PiconeRange

end

section

open Set Filter Function MeasureTheory Metric Topology

open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.GroundStateConvexity

namespace BlaschkeLebesgue.LogEstimate

lemma power_cutoff {p : ℝ} (hp : 1 < p) {K S : Set Plane} (hS : IsCompact S)
    (hSne : S.Nonempty) (hs : S ⊆ interior K) :
    ∃ (η : Plane → ℝ) (m C : ℝ), ContDiff ℝ ∞ η ∧ tsupport η ⊆ interior K ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧ 0 < m ∧ (∀ x ∈ S, m ≤ η x) ∧ 0 ≤ C ∧
        ∀ x, ‖fderiv ℝ η x‖ ≤ C*(η x)^((p-1)/p) := by
  obtain ⟨δ,hδ,hδs⟩ := hS.exists_cthickening_subset_open isOpen_interior hs
  obtain ⟨ζ,hsζ,hζ,hζr⟩ := (isOpen_thickening (E := S) (δ := δ)).exists_contDiff_support_eq (n := ⊤)
  have hζb (x : Plane) := hζr (mem_range_self x)
  have hζp x (hx : x ∈ S) : 0 < ζ x := by
    have hmem : x ∈ support ζ := hsζ ▸ (self_subset_thickening hδ S hx)
    exact (hζb x).1.lt_of_ne (Ne.symm hmem)
  have hζc : HasCompactSupport ζ := by
    apply (hS.cthickening (r := δ)).of_isClosed_subset (isClosed_tsupport _)
    rw [tsupport,hsζ]
    exact closure_thickening_subset_cthickening _ _
  obtain ⟨N,hN⟩ := exists_nat_ge p
  let η := fun x => ζ x ^ (N+1)
  have hη : ContDiff ℝ ∞ η := hζ.pow _
  have hηb x : 0 ≤ η x ∧ η x ≤ 1 := ⟨pow_nonneg (hζb x).1 _,pow_le_one₀ (hζb x).1 (hζb x).2⟩
  obtain ⟨x₀,h₀,hmin⟩ := hS.exists_isMinOn hSne hη.continuous.continuousOn
  obtain ⟨D,hD⟩ := (hζc.fderiv ℝ).exists_bound_of_continuous (hζ.continuous_fderiv (by simp))
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  let C := ((N:ℝ)+1)*D
  have hC0 : 0 ≤ C := mul_nonneg (by positivity) hD0
  refine ⟨η,η x₀,C,hη,?_,hηb,pow_pos (hζp _ h₀) _,fun x hx => hmin hx,hC0,?_⟩
  · have hsub : support η ⊆ support ζ := by
      intro x hx
      contrapose! hx
      simpa [η,mem_support] using (show ζ x = 0 by simpa only [notMem_support] using hx)
    exact (closure_mono hsub).trans (by rw [hsζ]; exact (closure_thickening_subset_cthickening _ _).trans hδs)
  intro x
  have hd := (hζ.differentiable (by simp) x).hasFDerivAt.pow (N+1)
  have hroot : (ζ x)^N ≤ (η x)^((p-1)/p) := by
    rw [show η x = (ζ x) ^ (N+1) from rfl,← Real.rpow_natCast,← Real.rpow_natCast,
      ← Real.rpow_mul (hζb x).1]
    apply Real.rpow_le_rpow_of_exponent_ge' (hζb x).1 (hζb x).2
    · positivity
    · rw [Nat.cast_add_one,← mul_div_assoc,div_le_iff₀ (zero_lt_one.trans hp)]
      nlinarith
  change ‖fderiv ℝ (fun y => ζ y^(N+1)) x‖ ≤ _
  rw [hd.fderiv,norm_smul,nsmul_eq_mul,Real.norm_of_nonneg (mul_nonneg (by positivity) (pow_nonneg (hζb x).1 _))]
  simp only [Nat.add_one_sub_one,Nat.cast_add_one]
  calc
    _ ≤ (((N:ℝ)+1)*(η x)^((p-1)/p))*D :=
      mul_le_mul (mul_le_mul_of_nonneg_left hroot (by positivity)) (hD x) (norm_nonneg _)
        (mul_nonneg (by positivity) (Real.rpow_nonneg (hηb x).1 _))
    _ = _ := by dsimp [C]; ring

theorem local_log_energy {p : ℝ} (hp : 1 < p) {K : Set Plane} (hK : IsCompact K)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (hu : Measurable u) (hG : Measurable G) (hnn : ∀ᵐ x, 0 ≤ u x)
    (hlambda : 0 ≤ firstEigenvalue K p)
    (he : (∫ x, ‖G x‖^p) = firstEigenvalue K p * (∫ x, |u x|^p))
    {S : Set Plane} (hS : IsCompact S) (hSK : S ⊆ interior K) :
    ∃ B : ℝ, ∀ ε : ℝ, 0 < ε → (∫ x in S, (‖G x‖/(u x+ε))^p) ≤ B := by
  rcases S.eq_empty_or_nonempty with rfl|hne
  · exact ⟨0,by simp⟩
  obtain ⟨η,m,C,hη,hsη,hηb,hm,hηm,hC,hd⟩ := power_cutoff hp hS hne hSK
  obtain ⟨B,hB⟩ := log_caccioppoli hp hK hz hu hG hnn hlambda he hη hsη
    (fun x => (hηb x).1) (fun x => (hηb x).2) hC hd
  refine ⟨B/m,?_⟩
  intro ε hε
  have hp0 := zero_lt_one.trans hp
  let g := fun x => (‖G x‖/(u x+ε))^p
  have hmη := hη.continuous.measurable
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hgn : ∀ᵐ x, 0 ≤ g x := hnn.mono fun x hx => Real.rpow_nonneg
    (div_nonneg (norm_nonneg _) (add_nonneg hx hε.le)) _
  have hgi : Integrable g := by
    apply ((energy_integrable hp0 hz.2.1).const_mul (ε^(-p))).mono' hg.aestronglyMeasurable
    filter_upwards [hnn,hgn] with x hx hx'
    rw [Real.norm_of_nonneg hx']
    change (‖G x‖/(u x+ε))^p ≤ ε^(-p)*‖G x‖^p
    rw [Real.div_rpow (norm_nonneg _) (add_nonneg hx hε.le),div_eq_mul_inv,← Real.rpow_neg (add_nonneg hx hε.le),mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hε (le_add_of_nonneg_left hx) (by linarith))
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hηi : Integrable (fun x => η x*g x) := hgi.bdd_mul hmη.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_of_nonneg (hηb x).1).trans_le (hηb x).2)
  apply (le_div_iff₀ hm).2
  rw [mul_comm,← integral_const_mul]
  calc
    _ ≤ ∫ x in S, η x*g x := by
      apply integral_mono_ae (hgi.integrableOn.const_mul _) hηi.integrableOn
      filter_upwards [ae_restrict_mem hS.measurableSet,ae_restrict_of_ae hgn] with x hx hx' using
        mul_le_mul_of_nonneg_right (hηm _ hx) hx'
    _ ≤ ∫ x, η x*g x := integral_mono_measure Measure.restrict_le_self
      (hgn.mono fun x hx => mul_nonneg (hηb x).1 hx) hηi
    _ ≤ _ := hB ε hε

end BlaschkeLebesgue.LogEstimate

end

section

open Set Filter Function Metric MeasureTheory Topology

open scoped RealInnerProductSpace ENNReal ContDiff Convolution

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.Polarization BlaschkeLebesgue.ShapeVariation

namespace BlaschkeLebesgue.DirectionalOrder

lemma zeroTrace_integrable {p : ℝ} (hp : 1 ≤ p) {K : Set Plane} (hK : IsCompact K)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G) : Integrable u := by
  obtain ⟨hu,_,f,hf,ht,_⟩ := hz
  have hc i : HasCompactSupport (f i) := hK.of_isClosed_subset (isClosed_tsupport _) ((hf i).2.trans interior_subset)
  have hfm i : MemLp (f i) (ENNReal.ofReal p) volume := (hf i).1.continuous.memLp_of_hasCompactSupport (hc i)
  obtain ⟨σ,_,hae⟩ := SymmetricMinimizers.exists_ae_subseq (lt_of_lt_of_le zero_lt_one hp) hfm hu ht
  apply ((hu.locallyIntegrable (ENNReal.one_le_ofReal.mpr hp)).integrableOn_isCompact hK).integrable_of_ae_notMem_eq_zero
  filter_upwards [hae] with x hx hnot
  have hfx i : f i x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hnot (interior_subset ((hf i).2 h)))
  exact tendsto_nhds_unique hx (by simpa only [hfx] using (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ))))

theorem outward_test_nonpos {u : Plane → ℝ} (hu : Measurable u) (hi : Integrable u)
    {n : Plane} (hn : ‖n‖ = 1)
    (hord : ∀ s : ℝ, 0 < s → ∀ᵐ x, ⟪n,x⟫ < s → u (mirror n s x) ≤ u x)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ)
    (hpos : ∀ x, 0 ≤ ψ x) (hhalf : ∀ x, ψ x ≠ 0 → 0 < ⟪n,x⟫) :
    -(∫ x, fderiv ℝ ψ x n * u x) ≤ 0 := by
  obtain ⟨t,ht,ht0,hord'⟩ := exists_ordered_shifts hu hn hord
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hψ (by simp)
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuous hψ.continuous
  let D (i : ℕ) (x : Plane) := (ψ (x - t i • n) - ψ x) / t i
  have hlim (x : Plane) : Tendsto (fun i => D i x) atTop (𝓝 (-(fderiv ℝ ψ x n))) := by
    have hline : HasDerivAt (fun a : ℝ => x - a • n) (-n) 0 := by
      simpa only [one_smul,sub_eq_add_neg,Pi.neg_apply,id_eq] using (((hasDerivAt_id (0:ℝ)).smul_const n).neg.const_add x)
    have hd' : HasDerivAt (fun a : ℝ => ψ (x - a • n)) (-(fderiv ℝ ψ x n)) 0 := by
      have h0 : fderiv ℝ ψ (x - (0:ℝ) • n) = fderiv ℝ ψ x := by simp
      simpa [Function.comp_def,h0] using
        ((hψ.differentiable (by simp) (x - (0:ℝ) • n)).hasFDerivAt.comp_hasDerivAt 0 hline)
    have htr : Tendsto t atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨ht0,.of_forall fun i => (ht i).1⟩
    simpa [D,div_eq_inv_mul,smul_eq_mul,Function.comp_def] using hd'.tendsto_slope_zero_right.comp htr
  have hbd (i : ℕ) (x : Plane) : ‖D i x‖ ≤ C := by
    rw [show D i x = _ from rfl, norm_div,Real.norm_of_nonneg (ht i).1.le,div_le_iff₀ (ht i).1]
    have hh := hC.dist_le_mul (x-t i • n) x
    simpa [dist_eq_norm, norm_smul,hn,Real.norm_of_nonneg (ht i).1.le] using hh
  have hconv : Tendsto (fun i => ∫ x, D i x * u x) atTop
      (𝓝 (∫ x, -(fderiv ℝ ψ x n) * u x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => C * ‖u x‖)
    · intro i
      exact ((((hψ.continuous.comp (continuous_id.sub continuous_const)).sub hψ.continuous).div_const _
        ).measurable.mul hu).aestronglyMeasurable
    · exact hi.norm.const_mul _
    · exact fun i => ae_of_all _ fun x => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hbd i x) (norm_nonneg _))
    · exact ae_of_all _ fun x => (hlim x).mul_const _
  have hip (s : Plane) : Integrable (fun x => ψ (x-s) * u x) :=
    hi.bdd_mul (hψ.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      (ae_of_all _ fun x => hB _)
  have hi0 : Integrable (fun x => ψ x * u x) := hi.bdd_mul hψ.continuous.aestronglyMeasurable (ae_of_all _ hB)
  have hnon (i : ℕ) : (∫ x, D i x * u x) ≤ 0 := by
    change (∫ x, ((ψ (x-t i • n)-ψ x)/t i)*u x) ≤ 0
    have hid (x : Plane) : ((ψ (x-t i • n)-ψ x)/t i)*u x =
        (ψ (x-t i • n)*u x - ψ x*u x)/t i := by ring
    simp_rw [hid]
    rw [integral_div, integral_sub (hip _) hi0]
    apply div_nonpos_of_nonpos_of_nonneg _ (ht i).1.le
    apply sub_nonpos.2
    rw [← integral_add_right_eq_self (fun x => ψ (x-t i • n)*u x) (t i • n)]
    simp only [add_sub_cancel_right]
    have hsift : Integrable (fun x => ψ x * u (x+t i • n)) := by
      simpa only [Function.comp_def,add_sub_cancel_right] using
        ((measurePreserving_add_right volume (t i • n)).integrable_comp_emb
          (MeasurableEquiv.addRight _).measurableEmbedding).2 (hip (t i • n))
    apply integral_mono_ae hsift hi0
    filter_upwards [hord' i] with x hx
    by_cases hz : ψ x = 0
    · simp [hz]
    · exact mul_le_mul_of_nonneg_left (hx (hhalf x hz)) (hpos x)
  simpa only [neg_mul,integral_neg] using le_of_tendsto hconv (.of_forall hnon)

theorem outward_weak_derivative_nonpos {p : ℝ} (hp : 1 ≤ p) {K : Set Plane} (hK : IsCompact K)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G) (hu : Measurable u)
    {n : Plane} (hn : ‖n‖ = 1)
    (hord : ∀ s : ℝ, 0 < s → ∀ᵐ x, ⟪n,x⟫ < s → u (mirror n s x) ≤ u x) :
    ∀ᵐ x, 0 < ⟪n,x⟫ → G x n ≤ 0 := by
  let b (k : ℕ) := 1/((k:ℝ)+1)
  have hb k : 0 < b k := by dsimp [b]; positivity
  let φ (k : ℕ) : ContDiffBump (0 : Plane) := ⟨b k/2,b k,half_pos (hb k),half_lt_self (hb k)⟩
  let v := fun x => G x n
  have hvm : MemLp v (ENNReal.ofReal p) volume :=
    (ContinuousLinearMap.apply ℝ ℝ n).comp_memLp' hz.2.1
  have hbr : Tendsto (fun k => (φ k).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := (2:ℝ)) hbr
    (Eventually.of_forall (fun k => show b k ≤ 2*(b k/2) by linarith))
    (hvm.locallyIntegrable (ENNReal.one_le_ofReal.mpr hp))
  filter_upwards [hae] with x hx hx0
  apply le_of_tendsto hx
  filter_upwards [hbr.eventually_lt_const hx0] with k hk
  let ψ (y : Plane) := (φ k).normed volume (x-y)
  have hψ : ContDiff ℝ 1 ψ := (φ k).contDiff_normed.comp (contDiff_const.sub contDiff_id)
  have hψs : HasCompactSupport ψ := by
    have h := (φ k).hasCompactSupport_normed (μ := volume) |>.comp_homeomorph
      ((Homeomorph.neg Plane).trans (Homeomorph.addLeft x))
    change HasCompactSupport (fun y : Plane => (φ k).normed volume (x + -y)) at h
    simpa only [ψ,sub_eq_add_neg] using h
  have hhalf (y : Plane) (hy : ψ y ≠ 0) : 0 < ⟪n,y⟫ := by
    have hmem : x-y ∈ support ((φ k).normed volume) := hy
    rw [(φ k).support_normed_eq] at hmem
    have hlen : ‖x-y‖ < (φ k).rOut := by simpa only [mem_ball, dist_zero_right] using hmem
    have hinner := real_inner_le_norm n (x-y)
    rw [hn,one_mul,inner_sub_right] at hinner
    linarith
  have hnon := outward_test_nonpos hu (zeroTrace_integrable hp hK hz) hn hord hψ hψs
    (fun y => (φ k).nonneg_normed _) hhalf
  rw [← weak_integration_by_parts hp hK hz hψ hψs n] at hnon
  rw [convolution_eq_swap]
  exact hnon

end BlaschkeLebesgue.DirectionalOrder

end

section

open Set Filter Function MeasureTheory Metric Topology

open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.GroundStateConvexity

open BlaschkeLebesgue.DirectionalOrder BlaschkeLebesgue.LogRegularization

namespace BlaschkeLebesgue.LogEstimate

noncomputable def positiveIndicator (u : Plane → ℝ) (x : Plane) : ℝ :=
  if 0 < u x then 1 else 0

private noncomputable def eps (k : ℕ) := Real.exp (-((k:ℝ)+1))

private noncomputable def factor (k : ℕ) := 1/((k:ℝ)+1)

private theorem eps_pos (k : ℕ) : 0 < eps k := Real.exp_pos _

private theorem eps_le (k : ℕ) : eps k ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

private theorem eps_lim : Tendsto eps atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))

private theorem factor_lim : Tendsto factor atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

private theorem normalized_log_limit {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k => factor k*logShift (eps k) t) atTop (𝓝 (if 0 < t then 1 else 0)) := by
  rcases ht.eq_or_lt with ht|ht
  · subst t
    simp [logShift_zero (eps_pos _)]
  simp only [if_pos ht]
  have hL := (Real.continuousAt_log ht.ne').tendsto.comp (by simpa only [add_zero] using eps_lim.const_add t)
  have ha := (factor_lim.mul hL).add_const 1
  rw [zero_mul,zero_add] at ha
  apply ha.congr
  intro k
  rw [(logShift_formula (eps_pos _) ht.le).1]
  simp only [eps,Real.log_exp,factor,Function.comp_apply]
  field_simp
  ring

private theorem normalized_log_bound {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    ‖factor k*logShift (eps k) t‖ ≤ 1+t := by
  rw [(logShift_formula (eps_pos _) ht).1]
  have ha : Real.log (eps k) ≤ Real.log (t+eps k) := Real.log_le_log (eps_pos _) (by linarith)
  have hb : Real.log (t+eps k) ≤ t := by linarith [Real.log_le_sub_one_of_pos (add_pos_of_nonneg_of_pos ht (eps_pos k)),eps_le k]
  have hf : 0 ≤ factor k := by dsimp [factor]; positivity
  have hf1 : factor k ≤ 1 := (div_le_one (by positivity : 0<(k:ℝ)+1)).2 (by linarith [Nat.cast_nonneg (α := ℝ) k])
  rw [Real.norm_of_nonneg (mul_nonneg hf (sub_nonneg.mpr ha)),mul_sub]
  have hk : factor k * Real.log (eps k) = -1 := by
    simp only [factor,eps,Real.log_exp]
    field_simp
  rw [hk]
  linarith [mul_le_mul_of_nonneg_left hb hf,mul_le_of_le_one_left ht hf1]

theorem positiveIndicator_derivative_zero {p : ℝ} (hp : 1 < p) {K : Set Plane} (hK : IsCompact K)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (hu : Measurable u) (hG : Measurable G) (hnn : ∀ᵐ x, 0 ≤ u x)
    (hlambda : 0 ≤ firstEigenvalue K p)
    (he : (∫ x, ‖G x‖^p) = firstEigenvalue K p * (∫ x, |u x|^p))
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ 1 ψ) (hsψ : tsupport ψ ⊆ interior K) (n : Plane) :
    (∫ x, fderiv ℝ ψ x n * positiveIndicator u x) = 0 := by
  let S := tsupport ψ
  have hS : IsCompact S := hK.of_isClosed_subset (isClosed_tsupport _) (hsψ.trans interior_subset)
  have hψs : HasCompactSupport ψ := hS
  let A (x : Plane) := fderiv ℝ ψ x n
  have hA : Continuous A := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hAs : HasCompactSupport A := hψs.fderiv_apply ℝ n
  have hui := zeroTrace_integrable hp.le hK hz
  obtain ⟨B,hB⟩ := local_log_energy hp hK hz hu hG hnn hlambda he hS hsψ
  let Y (k : ℕ) (x : Plane) := logShift (eps k) (u x)
  have hmY k : Measurable (Y k) := (logShift_smooth (eps_pos k)).continuous.measurable.comp hu
  have hYi k := hz.smooth_comp hK hp.le (logShift_smooth (eps_pos k)) (logShift_zero (eps_pos k))
    (C := ⟨1/(eps k/2),by have := eps_pos k; positivity⟩) (logShift_deriv_bound (eps_pos k))
  have hident k := weak_integration_by_parts hp.le hK (hYi k) (ψ := ψ) hψ hψs n
  have hlimA : Tendsto (fun k => ∫ x, A x * (factor k * Y k x)) atTop
      (𝓝 (∫ x, A x*positiveIndicator u x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖A x‖ + ‖A x‖*‖u x‖)
    · exact fun k => (hA.measurable.mul (measurable_const.mul (hmY k))).aestronglyMeasurable
    · obtain ⟨C,hC⟩ := hAs.exists_bound_of_continuous hA
      exact (hA.integrable_of_hasCompactSupport hAs).norm.add (hui.norm.bdd_mul
        hA.norm.aestronglyMeasurable (ae_of_all _ fun x => by simpa only [norm_norm] using hC x))
    · intro k
      filter_upwards [hnn] with x hx
      rw [norm_mul]
      have hb := mul_le_mul_of_nonneg_left (normalized_log_bound hx k) (norm_nonneg (A x))
      change ‖A x‖ * ‖factor k * logShift (eps k) (u x)‖ ≤ _
      rw [Real.norm_of_nonneg hx]
      linarith only [hb,mul_add (‖A x‖) 1 (u x),mul_one (‖A x‖)]
    · filter_upwards [hnn] with x hx using (normalized_log_limit hx).const_mul (A x)
  obtain ⟨C,hC⟩ := hψs.exists_bound_of_continuous hψ.continuous
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hlocal k : (∫ x in S, ‖G x‖/(u x+eps k)) ≤ volume.real S+B := by
    let g x := ‖G x‖/(u x+eps k)
    have hg : Measurable g := by dsimp [g]; fun_prop
    have hgp : Integrable (fun x => g x ^ p) := by
      apply ((energy_integrable (zero_lt_one.trans hp) hz.2.1).const_mul ((eps k)^(-p))).mono' (hg.pow_const p).aestronglyMeasurable
      filter_upwards [hnn] with x hx
      have hgx : 0 ≤ g x := div_nonneg (norm_nonneg _) (add_nonneg hx (eps_pos k).le)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hgx _)]
      change (‖G x‖/(u x+eps k))^p ≤ (eps k)^(-p)*‖G x‖^p
      rw [Real.div_rpow (norm_nonneg _) (add_nonneg hx (eps_pos k).le),div_eq_mul_inv,
        ← Real.rpow_neg (add_nonneg hx (eps_pos k).le),mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (eps_pos k) (by linarith) (by linarith))
        (Real.rpow_nonneg (norm_nonneg _) _)
    have hOne : IntegrableOn (fun _ : Plane => (1:ℝ)) S := integrableOn_const hS.measure_lt_top.ne
    have hgn : 0 ≤ᵐ[volume.restrict S] g := ae_restrict_of_ae (hnn.mono fun x hx =>
      div_nonneg (norm_nonneg _) (add_nonneg hx (eps_pos k).le))
    have hi := integral_mono_of_nonneg hgn (hOne.add hgp.integrableOn) (hgn.mono fun x hx => by
      change g x ≤ 1+(g x)^p
      rcases le_total (g x) 1 with h|h
      · linarith [Real.rpow_nonneg hx p]
      · have h' := Real.rpow_le_rpow_of_exponent_le h hp.le
        rw [Real.rpow_one] at h'
        linarith)
    change (∫ x in S, g x) ≤ ∫ x in S, (1+g x^p) at hi
    rw [integral_add hOne hgp.integrableOn,setIntegral_const,smul_eq_mul,mul_one] at hi
    exact hi.trans (add_le_add le_rfl (hB _ (eps_pos k)))
  let Z (k : ℕ) (x : Plane) := ψ x*((deriv (logShift (eps k)) (u x) • G x) n)
  have hbound k : ‖∫ x, Z k x‖ ≤ (C*‖n‖)*(volume.real S+B) := by
    have hinn : (∫ x, Z k x) = ∫ x in S, Z k x := (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by simp [Z,image_eq_zero_of_notMem_tsupport hx])).symm
    rw [hinn]
    have hgI : IntegrableOn (fun x => ‖G x‖/(u x+eps k)) S := by
      have hGi := hz.2.1.locallyIntegrable (ENNReal.one_le_ofReal.mpr hp.le)
      apply ((hGi.integrableOn_isCompact hS).norm.div_const (eps k)).mono' (hG.norm.div (hu.add measurable_const)).aestronglyMeasurable
      filter_upwards [ae_restrict_of_ae hnn] with x hx
      change ‖‖G x‖/(u x+eps k)‖ ≤ ‖G x‖ / eps k
      rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (add_nonneg hx (eps_pos k).le))]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (eps_pos k) (by linarith)
    calc
      _ ≤ ∫ x in S, ‖Z k x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in S, (C*‖n‖)*(‖G x‖/(u x+eps k)) := by
        apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hgI.const_mul _)
        filter_upwards [ae_restrict_of_ae hnn] with x hx
        have hd := (logShift_formula (eps_pos k) hx).2
        have hb := mul_le_mul (hC x) ((G x).le_opNorm n) (norm_nonneg _) hC0
        change ‖ψ x*(deriv (logShift (eps k)) (u x) * G x n)‖ ≤ _
        rw [norm_mul,norm_mul,hd,Real.norm_of_nonneg (div_nonneg zero_le_one (add_nonneg hx (eps_pos k).le))]
        have d := div_le_div_of_nonneg_right hb (add_nonneg hx (eps_pos k).le)
        change ‖ψ x‖ * (1/(u x+eps k)*‖G x n‖) ≤ (C*‖n‖)*(‖G x‖/(u x+eps k))
        calc
          _ = (‖ψ x‖*‖G x n‖)/(u x+eps k) := by ring
          _ ≤ (C*(‖G x‖*‖n‖))/(u x+eps k) := d
          _ = _ := by ring
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hlocal _) (mul_nonneg hC0 (norm_nonneg _))
  have hzlim : Tendsto (fun k => ∫ x, A x*(factor k*Y k x)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    apply squeeze_zero (fun k => norm_nonneg _) (g := fun k => factor k*((C*‖n‖)*(volume.real S+B)))
    · intro k
      have heq : (∫ x, A x*(factor k*Y k x)) = -(factor k * ∫ x, Z k x) := by
        have hh : (∫ x, A x*Y k x) = -(∫ x, Z k x) := by
          have hw := hident k
          change (∫ x, Z k x) = -(∫ x, A x*Y k x) at hw
          linarith
        rw [show (∫ x, A x*(factor k*Y k x)) = factor k*(∫ x, A x*Y k x) from
          by rw [← integral_const_mul]; congr 1; funext x; ring,hh]; ring
      rw [heq,norm_neg,norm_mul,Real.norm_of_nonneg (show 0 ≤ factor k by dsimp [factor]; positivity)]
      exact mul_le_mul_of_nonneg_left (hbound k) (by dsimp [factor]; positivity)
    · simpa only [zero_mul] using factor_lim.mul_const ((C*‖n‖)*(volume.real S+B))
  exact tendsto_nhds_unique hlimA hzlim

end BlaschkeLebesgue.LogEstimate

end

section

open Set Filter Function MeasureTheory Metric Topology

open scoped ContDiff Convolution

open OMA.S_arxiv_2011_07244

namespace BlaschkeLebesgue.DistributionConstant

private lemma line_test_deriv {f w : Plane → ℝ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (hw : Integrable w) (x v : Plane) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ y, f (x+s • v-y)*w y)
      (∫ y, fderiv ℝ f (x+t • v-y) v * w y) t := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hf.continuous
  have hDf := hf.continuous_fderiv (by simp)
  obtain ⟨D,hD⟩ := (hs.fderiv ℝ).exists_bound_of_continuous hDf
  have hm (s : ℝ) : Continuous (fun y => f (x+s • v-y)) := hf.continuous.comp (continuous_const.sub continuous_id)
  have hdm (s : ℝ) : Continuous (fun y => fderiv ℝ f (x+s • v-y) v) :=
    (hDf.comp (continuous_const.sub continuous_id)).clm_apply continuous_const
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (x₀ := t) univ_mem
    (F := fun s y => f (x+s • v-y)*w y) (F' := fun s y => fderiv ℝ f (x+s • v-y) v*w y)
    (Eventually.of_forall fun s => (hm s).aestronglyMeasurable.mul hw.1)
    (hw.bdd_mul (hm t).aestronglyMeasurable (ae_of_all _ fun y => hC _))
    ((hdm t).aestronglyMeasurable.mul hw.1) (bound := fun y => (D*‖v‖)*‖w y‖) ?_
    (hw.norm.const_mul _) ?_).2
  · filter_upwards with y
    intro s _
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact ((fderiv ℝ f _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _))
  · filter_upwards with y
    intro s _
    have hline : HasDerivAt (fun b : ℝ => x+b • v-y) v s := by
      simpa only [one_smul,id_eq] using ((((hasDerivAt_id s).smul_const v).const_add x).sub_const y)
    exact (((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hline).mul_const (w y))

theorem ae_constant_of_test_derivative_zero {O : Set Plane} (hO : IsOpen O) (hconv : Convex ℝ O)
    {w : Plane → ℝ} (hw : Integrable w)
    (hD : ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → tsupport ψ ⊆ O → ∀ v : Plane,
      (∫ z, fderiv ℝ ψ z v * w z) = 0) :
    ∃ c : ℝ, ∀ᵐ x, x ∈ O → w x = c := by
  rcases O.eq_empty_or_nonempty with rfl|hne
  · exact ⟨0,by simp⟩
  let b (k : ℕ) := 1/((k:ℝ)+1)
  have hb k : 0 < b k := by dsimp [b]; positivity
  let φ (k : ℕ) : ContDiffBump (0 : Plane) := ⟨b k/2,b k,half_pos (hb k),half_lt_self (hb k)⟩
  have hbr : Tendsto (fun k => (φ k).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := (2:ℝ)) hbr
    (Eventually.of_forall (fun k => show b k ≤ 2*(b k/2) by linarith)) hw.locallyIntegrable
  obtain ⟨x,hx,hxl⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae ((hO.measure_pos_iff volume).2 hne).ne'
    (ae_restrict_of_ae hlim)
  refine ⟨w x,?_⟩
  filter_upwards [hlim] with y hyl hy
  let v := y-x
  let ℓ (t : ℝ) := x+t • v
  let S := ℓ '' Icc (0:ℝ) 1
  have hℓ : Continuous ℓ := continuous_const.add (continuous_id.smul continuous_const)
  have hS : IsCompact S := isCompact_Icc.image hℓ
  have hSO : S ⊆ O := by
    rintro z ⟨t,ht,rfl⟩
    have h := hconv hx hy (a := 1-t) (b := t) (by linarith [ht.2]) ht.1 (by ring)
    have he : ℓ t = (1-t) • x + t • y := by dsimp [ℓ,v]; module
    rwa [he]
  obtain ⟨δ,hδ,hδO⟩ := hS.exists_cthickening_subset_open hO hSO
  have hpair : ∀ᶠ k in atTop, TrialMollification.smooth (φ k) w y = TrialMollification.smooth (φ k) w x := by
    filter_upwards [hbr.eventually_lt_const hδ] with k hk
    let f := (φ k).normed volume
    let J (t : ℝ) := ∫ z, f (ℓ t-z)*w z
    have hJ (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt J 0 t := by
      have h := line_test_deriv ((φ k).contDiff_normed (μ := volume)) ((φ k).hasCompactSupport_normed (μ := volume)) hw x v t
      let ψ (z : Plane) := f (ℓ t-z)
      have hψ : ContDiff ℝ 1 ψ := (φ k).contDiff_normed.comp (contDiff_const.sub contDiff_id)
      have hψs : tsupport ψ ⊆ O := by
        have hsupp : tsupport ψ = (Homeomorph.subLeft (ℓ t)) ⁻¹' tsupport f :=
          tsupport_comp_eq_preimage f (Homeomorph.subLeft (ℓ t))
        rw [hsupp,show tsupport f = closedBall 0 (φ k).rOut from (φ k).tsupport_normed_eq]
        intro z hz
        have hd : dist z (ℓ t) ≤ (φ k).rOut := by
          change dist (ℓ t-z) 0 ≤ _ at hz
          rw [dist_zero_right] at hz
          rwa [dist_comm,dist_eq_norm]
        exact hδO (mem_cthickening_of_dist_le _ (ℓ t) δ S (mem_image_of_mem _ ht) (hd.trans hk.le))
      have hχD (z : Plane) : fderiv ℝ ψ z v = -(fderiv ℝ f (ℓ t-z) v) := by
        have hlinear := (hasFDerivAt_const (𝕜 := ℝ) (ℓ t) z).sub (hasFDerivAt_id (𝕜 := ℝ) z)
        have hf := ((φ k).contDiff_normed (μ := volume) (n := 1)).differentiable (by simp) (ℓ t-z)
        have h := (hf.hasFDerivAt.comp z hlinear).fderiv
        change fderiv ℝ ψ z = _ at h
        rw [h]
        simp [f]
      have hzero := hD ψ hψ hψs v
      simp only [hχD,neg_mul,integral_neg,neg_eq_zero] at hzero
      change HasDerivAt J (∫ z, fderiv ℝ f (ℓ t-z) v*w z) t at h
      rwa [hzero] at h
    have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
      (fun t ht => hJ t (by simpa only [uIcc_of_le zero_le_one] using ht))
      (continuous_const.intervalIntegrable ..)
    have h01 : J 1=J 0 := sub_eq_zero.mp (by simpa using hd.symm)
    simpa [J,ℓ,v,TrialMollification.smooth,convolution_eq_swap,ContinuousLinearMap.lsmul_apply,smul_eq_mul] using h01
  exact tendsto_nhds_unique (hyl.congr' hpair) hxl

end BlaschkeLebesgue.DistributionConstant

end

section

open Set Filter Function MeasureTheory Metric Topology

open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.GroundStateConvexity

open BlaschkeLebesgue.DirectionalOrder BlaschkeLebesgue.LogEstimate

namespace BlaschkeLebesgue.GroundStatePositivity

lemma zero_off_interior {p : ℝ} (hp : 0 < p) {K : Set Plane} (hK : IsCompact K)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G) :
    ∀ᵐ x, x ∉ interior K → u x = 0 := by
  obtain ⟨hu,_,f,hf,ht,_⟩ := hz
  have hc i : HasCompactSupport (f i) := hK.of_isClosed_subset (isClosed_tsupport _) ((hf i).2.trans interior_subset)
  have hfm i : MemLp (f i) (ENNReal.ofReal p) volume := (hf i).1.continuous.memLp_of_hasCompactSupport (hc i)
  obtain ⟨σ,_,hae⟩ := SymmetricMinimizers.exists_ae_subseq hp hfm hu ht
  filter_upwards [hae] with x hx hnot
  have hfx i : f i x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hnot ((hf i).2 h))
  exact tendsto_nhds_unique hx (by simpa only [hfx] using (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ))))

theorem positive_ae_interior {p : ℝ} (hp : 1 < p) {K : Set Plane} (hK : IsCompact K)
    (hconv : Convex ℝ K) {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (hu : Measurable u) (hG : Measurable G) (hnn : ∀ᵐ x, 0 ≤ u x) (hM : 0 < ∫ x, |u x|^p)
    (he : (∫ x, ‖G x‖^p) = firstEigenvalue K p * (∫ x, |u x|^p)) :
    ∀ᵐ x, x ∈ interior K → 0 < u x := by
  have hp0 := zero_lt_one.trans hp
  have hlambda : 0 ≤ firstEigenvalue K p :=
    nonneg_of_mul_nonneg_left (he ▸ integral_nonneg (f := fun x => ‖G x‖^p)
      (fun _ => Real.rpow_nonneg (norm_nonneg _) _)) hM
  let w := positiveIndicator u
  have hzero := zero_off_interior hp0 hK hz
  have hwi : Integrable w := by
    have hm : Measurable w := Measurable.ite (measurableSet_lt measurable_const hu) measurable_const measurable_const
    have hI : IntegrableOn w K := by
      apply (integrableOn_const (C := (1:ℝ)) hK.measure_lt_top.ne).mono' hm.aestronglyMeasurable
      filter_upwards with x
      simp only [w,positiveIndicator]
      split <;> norm_num
    apply hI.integrable_of_ae_notMem_eq_zero
    filter_upwards [hzero] with x hx hh
    simp [w,positiveIndicator,hx (fun hx' => hh (interior_subset hx'))]
  obtain ⟨c,hc⟩ := DistributionConstant.ae_constant_of_test_derivative_zero isOpen_interior hconv.interior hwi
    (fun ψ hψ hs n => positiveIndicator_derivative_zero hp hK hz hu hG hnn hlambda he hψ hs n)
  have hc1 : c = 1 := by
    by_contra hne
    have hux : ∀ᵐ x, u x = 0 := by
      filter_upwards [hc,hzero,hnn] with x hx h0 hn
      by_cases hi : x ∈ interior K
      · by_contra hneq
        have hpos := lt_of_le_of_ne hn (Ne.symm hneq)
        exact hne (by simpa only [w,positiveIndicator,if_pos hpos] using (hx hi).symm)
      · exact h0 hi
    have hM0 : (∫ x, |u x|^p) = 0 := by
      rw [← integral_zero (α := Plane) (G := ℝ) (μ := volume)]
      apply integral_congr_ae
      filter_upwards [hux] with x hx using by simp [hx,Real.zero_rpow hp0.ne']
    exact hM.ne' hM0
  filter_upwards [hc] with x hx hi
  by_contra hnot
  simpa [w,positiveIndicator,hnot,hc1] using hx hi

theorem local_log_gradient_integrable {p : ℝ} (hp : 1 < p) {K : Set Plane} (hK : IsCompact K)
    (hconv : Convex ℝ K) {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (hu : Measurable u) (hG : Measurable G) (hnn : ∀ᵐ x, 0 ≤ u x) (hM : 0 < ∫ x, |u x|^p)
    (he : (∫ x, ‖G x‖^p) = firstEigenvalue K p * (∫ x, |u x|^p))
    {S : Set Plane} (hS : IsCompact S) (hSK : S ⊆ interior K) :
    IntegrableOn (fun x => (‖G x‖/u x)^p) S := by
  let μ := (volume : Measure Plane).restrict S
  have hp0 := zero_lt_one.trans hp
  have hlambda : 0 ≤ firstEigenvalue K p :=
    nonneg_of_mul_nonneg_left (he ▸ integral_nonneg (f := fun x => ‖G x‖^p)
      (fun _ => Real.rpow_nonneg (norm_nonneg _) _)) hM
  have hpos : ∀ᵐ x ∂μ, 0 < u x := by
    filter_upwards [ae_restrict_mem hS.measurableSet,ae_restrict_of_ae
      (positive_ae_interior hp hK hconv hz hu hG hnn hM he)] with x hx h using h (hSK hx)
  obtain ⟨B,hB⟩ := local_log_energy hp hK hz hu hG hnn hlambda he hS hSK
  let ε (k : ℕ) := 1/((k:ℝ)+1)
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hεL : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let F (k : ℕ) (x : Plane) := (‖G x‖/(u x+ε k))^p
  let f := fun x => (‖G x‖/u x)^p
  have hmF k : Measurable (F k) := by dsimp [F]; fun_prop
  have hmf : Measurable f := by dsimp [f]; fun_prop
  have hfi k : Integrable (F k) μ := by
    apply (((energy_integrable hp0 hz.2.1).const_mul ((ε k)^(-p))).integrableOn (s := S)).mono' (hmF k).aestronglyMeasurable
    filter_upwards [hpos] with x hx
    have ha := add_pos hx (hε k)
    change ‖(‖G x‖/(u x+ε k))^p‖ ≤ (ε k)^(-p)*‖G x‖^p
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg (norm_nonneg _) ha.le) _),
      Real.div_rpow (norm_nonneg _) ha.le,div_eq_mul_inv,← Real.rpow_neg ha.le,mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (hε k) (by linarith) (by linarith)) (Real.rpow_nonneg (norm_nonneg _) _)
  have hfnn k : 0 ≤ᵐ[μ] F k := hpos.mono fun x hx => Real.rpow_nonneg (div_nonneg (norm_nonneg _) (add_pos hx (hε k)).le) _
  have hfl : ∀ᵐ x ∂μ, Tendsto (fun k => F k x) atTop (𝓝 (f x)) := by
    filter_upwards [hpos] with x hx
    have hlim := (tendsto_const_nhds (x := ‖G x‖)).div (hεL.const_add (u x))
      (show u x + 0 ≠ 0 by simpa using hx.ne')
    simpa only [F,f,add_zero,Pi.div_apply] using hlim.rpow_const (p := p) (Or.inr hp0.le)
  have hL : (∫⁻ x, ‖f x‖ₑ ∂μ) ≤ ENNReal.ofReal B := by
    calc
      _ = ∫⁻ x, liminf (fun k => ‖F k x‖ₑ) atTop ∂μ := lintegral_congr_ae
        (hfl.mono fun x hx => hx.enorm.liminf_eq.symm)
      _ ≤ _ := lintegral_liminf_le (fun k => (hmF k).enorm)
      _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal B) atTop := by
        apply liminf_le_liminf (.of_forall fun k => ?_)
        rw [← ofReal_integral_norm_eq_lintegral_enorm (hfi k)]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ = ∫ x, F k x ∂μ := integral_congr_ae ((hfnn k).mono fun x hx => Real.norm_of_nonneg hx)
          _ ≤ _ := hB _ (hε k)
      _ = _ := liminf_const _
  exact ⟨hmf.aestronglyMeasurable,hL.trans_lt ENNReal.ofReal_lt_top⟩

end BlaschkeLebesgue.GroundStatePositivity

end

section

open Set Filter MeasureTheory Function

open scoped Topology ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.GroundStateConvexity BlaschkeLebesgue.Polarization

open BlaschkeLebesgue.MixedBoundaryTests BlaschkeLebesgue.DirectionalOrder

namespace BlaschkeLebesgue.ShapeVariation

theorem dominated_lp_zero {V E : Type} [NormedAddCommGroup V] [NormedAddCommGroup E]
    {p : ℝ} (hp : 0 < p) {f : ℕ → Plane → V} (hm : ∀ j, AEStronglyMeasurable (f j) volume)
    {g : Plane → E} (hg : MemLp g (ENNReal.ofReal p) volume) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ j, ∀ᵐ x, ‖f j x‖ ≤ C*‖g x‖) (ht : ∀ᵐ x, Tendsto (fun j => f j x) atTop (𝓝 0)) :
    Tendsto (fun j => lpNorm (f j) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  have hlim : Tendsto (fun j => ∫ x, ‖f j x‖^p) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (fun x => C^p*‖g x‖^p)
      (fun j => (Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable (hm j).norm)
      ((energy_integrable hp hg).const_mul (C^p))
      (fun j => (hb j).mono fun x hx => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),←Real.mul_rpow hC (norm_nonneg _)]
        exact Real.rpow_le_rpow (norm_nonneg _) hx hp.le)
      (f := fun _ => (0:ℝ)) (ht.mono fun x hx => by
        simpa only [norm_zero,Real.zero_rpow hp.ne'] using hx.norm.rpow_const (p := p) (Or.inr hp.le))
    simpa only [integral_zero] using h
  have hh := hlim.rpow_const (p := p⁻¹) (Or.inr (inv_nonneg.mpr hp.le))
  rw [Real.zero_rpow (inv_ne_zero hp.ne')] at hh
  apply hh.congr
  intro j
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp [hp]) (by simp) (hm j),ENNReal.toReal_ofReal hp.le]

set_option maxHeartbeats 900000 in
theorem ZeroTraceTrial.posPart {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1 ≤ p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (hu : Measurable u) :
    ZeroTraceTrial K p (fun x => max 0 (u x)) ({x | 0<u x}.indicator G) := by
  have hp0 := zero_lt_one.trans_le hp
  let P := {x | 0<u x}
  have hP : MeasurableSet P := measurableSet_lt measurable_const hu
  let ε (j : ℕ) := 1/((j:ℝ)+1)
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let v (j : ℕ) (x : Plane) := clip (ε j) (u x)
  let H (j : ℕ) (x : Plane) : Plane →L[ℝ] ℝ := rise (ε j) (u x) • G x
  have hV (j : ℕ) : ZeroTraceTrial K p (v j) (H j) := by
    have hd (t : ℝ) := (clip_deriv (ε j) t).deriv
    simpa only [hd,Function.comp_def,v,H] using hz.smooth_comp hK hp (smooth_clip _)
      (clip_zero (hε j) (hε j).le) (C := 1) (fun t => by
        rw [hd,rise,Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _)
  have hm : MemLp (fun x => max 0 (u x)) (ENNReal.ofReal p) volume :=
    hz.1.norm.mono' (measurable_const.max hu).aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_of_nonneg (le_max_left ..),Real.norm_eq_abs]; exact max_le (abs_nonneg _) (le_abs_self _))
  have hMG : MemLp (P.indicator G) (ENNReal.ofReal p) volume := MemLp.indicator (f := G) (p := ENNReal.ofReal p) (μ := volume) hP hz.2.1
  apply zeroTrace_of_limit (u := v) (G := H) (H := P.indicator G) hK hp hV hm hMG
  · apply dominated_lp_zero (f := fun j => v j-(fun x => max 0 (u x))) hp0 (fun j => (hV j).1.1.sub hm.1) hz.1 (C := 1) zero_le_one
    · intro j
      apply Eventually.of_forall
      intro x
      change ‖clip (ε j) (u x)-max 0 (u x)‖ ≤ 1*‖u x‖
      have hb := clip_bounds (hε j) (u x)
      rw [one_mul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hb.2.1),Real.norm_eq_abs]
      linarith [hb.1,max_le (abs_nonneg (u x)) (le_abs_self (u x))]
    · apply Eventually.of_forall
      intro x
      have hlow : Tendsto (fun j => -(2*ε j)) atTop (𝓝 0) := by
        simpa using (hεlim.const_mul 2).neg
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      · intro j; have h := (clip_bounds (hε j) (u x)).2.2
        change -(2*ε j) ≤ clip (ε j) (u x)-max 0 (u x); linarith
      · exact fun j => sub_nonpos.mpr (clip_bounds (hε j) _).2.1
  · apply dominated_lp_zero (f := fun j => H j-P.indicator G) (g := G) hp0 (fun j => (hV j).2.1.1.sub hMG.1) hz.2.1 (C := 2) (by norm_num)
    · intro j
      apply Eventually.of_forall
      intro x
      apply (norm_sub_le _ _).trans
      have hsa : ‖H j x‖ ≤ ‖G x‖ := by
        change ‖rise (ε j) (u x) • G x‖ ≤ _
        rw [norm_smul,rise,Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
      have hsb := norm_indicator_le_norm_self (s := P) G x
      change ‖H j x‖ + ‖P.indicator G x‖ ≤ _
      linarith
    · apply Eventually.of_forall
      intro x
      apply tendsto_const_nhds.congr'
      by_cases hx : 0 < u x
      · filter_upwards [((hεlim.const_mul 2).eventually_lt_const (show 2*0 < u x by simpa using hx))] with j hj
        change 0 = rise (ε j) (u x) • G x-P.indicator G x
        have hh : rise (ε j) (u x) = 1 := Real.smoothTransition.one_of_one_le ((one_le_div (hε j)).mpr (by linarith))
        rw [hh,one_smul,indicator_of_mem (show x ∈ P from hx),sub_self]
      · apply Eventually.of_forall; intro j
        change 0 = rise (ε j) (u x) • G x-P.indicator G x
        have hh : rise (ε j) (u x) = 0 := Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith [le_of_not_gt hx,hε j]) (hε j).le)
        rw [hh,zero_smul,indicator_of_notMem (show x ∉ P from hx),sub_self]

theorem ZeroTraceTrial.sub {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1 ≤ p)
    {u v : Plane → ℝ} {G H : Plane → Plane →L[ℝ] ℝ} (hu : ZeroTraceTrial K p u G)
    (hv : ZeroTraceTrial K p v H) : ZeroTraceTrial K p (u-v) (G-H) := by
  have he : (-1:ℝ) • H = -H := neg_one_smul ℝ H
  simpa only [he,neg_one_smul,←sub_eq_add_neg] using hu.add_smul hK hp hv (-1)

theorem ZeroTraceTrial.weak_gradient_unique_zero {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1 ≤ p)
    {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p 0 G) : ∀ᵐ x, G x = 0 := by
  have hdir (n : Plane) : (fun x => G x n) =ᵐ[volume] 0 := by
    apply ae_eq_of_integral_contDiff_smul_eq
    · exact (((ContinuousLinearMap.apply ℝ ℝ n).comp_memLp' hz.2.1).locallyIntegrable (ENNReal.one_le_ofReal.mpr hp))
    · exact locallyIntegrable_zero
    · intro ψ hψ hc
      simpa only [smul_eq_mul,Pi.zero_apply,mul_zero,integral_zero,neg_zero] using
        weak_integration_by_parts hp hK hz (hψ.of_le (by simp)) hc n
  let b := PiLp.basisFun 2 ℝ (Fin 2)
  filter_upwards [ae_all_iff.mpr (fun i => hdir (b i))] with x hx
  exact ContinuousLinearMap.ext fun z => LinearMap.congr_fun (b.ext (f₁ := (G x).toLinearMap)
    (f₂ := 0) hx) z

theorem ZeroTraceTrial.add {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1 ≤ p)
    {u v : Plane → ℝ} {G H : Plane → Plane →L[ℝ] ℝ} (hu : ZeroTraceTrial K p u G)
    (hv : ZeroTraceTrial K p v H) : ZeroTraceTrial K p (u+v) (G+H) := by
  simpa only [one_smul] using hu.add_smul hK hp hv (1:ℝ)

theorem ZeroTraceTrial.neg {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1 ≤ p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hu : ZeroTraceTrial K p u G) :
    ZeroTraceTrial K p (-u) (-G) := by
  have hzero : ZeroTraceTrial K p 0 0 := by simpa only [sub_self] using hu.sub hK hp hu
  simpa only [zero_sub] using hzero.sub hK hp hu

theorem ZeroTraceTrial.zero_level {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1 ≤ p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (hu : Measurable u) : ∀ᵐ x, u x = 0 → G x = 0 := by
  have hP := hz.posPart hK hp hu
  have hN := (hz.neg hK hp).posPart hK hp hu.neg
  have h := (hz.sub hK hp hP).add hK hp hN
  have he : (u-(fun x => max 0 (u x)))+(fun x => max 0 ((-u) x))=0 := by
    funext x
    change u x-max 0 (u x)+max 0 (-u x)=0
    rcases le_total 0 (u x) with h | h <;> simp [h]
  rw [he] at h
  filter_upwards [h.weak_gradient_unique_zero hK hp] with x hx
  intro heq
  change G x-{x | 0 < u x}.indicator G x+{x | 0 < (-u) x}.indicator (-G) x=0 at hx
  simpa [heq] using hx

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Filter Function MeasureTheory Metric Topology

open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.GroundStateConvexity

open BlaschkeLebesgue.DirectionalOrder BlaschkeLebesgue.LogRegularization

namespace BlaschkeLebesgue.LogRatioRigidity

noncomputable def ratioTest (u v : Plane → ℝ) (x : Plane) :=
  Real.smoothTransition (Real.log (v x) - Real.log (u x))

private lemma slope_zero {s : ℝ} (hs : s ≤ 0) : deriv Real.smoothTransition s = 0 := by
  apply IsLocalMin.deriv_eq_zero
  exact .of_forall fun t => (Real.smoothTransition.zero_of_nonpos hs) ▸ Real.smoothTransition.nonneg t

private lemma slope_bound : ∃ C : ℝ≥0, ∀ s, ‖deriv Real.smoothTransition s‖ ≤ C := by
  have hd := (Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by simp)
  have hc : HasCompactSupport (deriv Real.smoothTransition) := by
    apply isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (s := Icc (0:ℝ) 1)
    apply closure_minimal _ isClosed_Icc
    intro x hx
    change deriv Real.smoothTransition x ≠ 0 at hx
    refine ⟨le_of_not_gt (fun h => hx (slope_zero h.le)),le_of_not_gt (fun h => hx ?_)⟩
    apply IsLocalMax.deriv_eq_zero
    exact .of_forall fun t => (Real.smoothTransition.one_of_one_le h.le) ▸ Real.smoothTransition.le_one t
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hd
  exact ⟨⟨C,(norm_nonneg _).trans (hC 0)⟩,hC⟩

private noncomputable def eps (k : ℕ) := 1/((k:ℝ)+1)

private lemma eps_pos (k : ℕ) : 0 < eps k := by dsimp [eps]; positivity

private lemma eps_lim : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

private lemma logdiff_limit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun k => logShift (eps k) b - logShift (eps k) a) atTop (𝓝 (Real.log b - Real.log a)) := by
  have h (x : ℝ) (hx : 0 < x) := (Real.continuousAt_log hx.ne').tendsto.comp
    (show Tendsto (fun k => x+eps k) atTop (𝓝 x) by simpa only [add_zero] using eps_lim.const_add x)
  apply ((h b hb).sub (h a ha)).congr
  intro k
  rw [(logShift_formula (eps_pos _) hb.le).1,(logShift_formula (eps_pos _) ha.le).1]
  simp only [Function.comp_apply]
  ring

private lemma dir_bound (A : Plane →L[ℝ] ℝ) (n : Plane) {t d : ℝ} (ht : 0 < t) (hd : 0 < d) :
    ‖(1/(t+d))*A n‖ ≤ ‖n‖*(‖A‖/t) := by
  rw [norm_mul,Real.norm_of_nonneg (one_div_pos.mpr (add_pos ht hd)).le]
  calc
    _ ≤ (1/t)*(‖A‖*‖n‖) := mul_le_mul (one_div_le_one_div_of_le ht (by linarith))
      (A.le_opNorm n) (norm_nonneg _) (one_div_pos.mpr ht).le
    _ = _ := by ring

private lemma dir_limit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B : Plane →L[ℝ] ℝ)
    (h : a < b → a • B = b • A) (n : Plane) :
    Tendsto (fun k => deriv Real.smoothTransition (logShift (eps k) b - logShift (eps k) a) *
      (1/(b+eps k)*B n - 1/(a+eps k)*A n)) atTop (𝓝 0) := by
  have hrec (t : ℝ) (ht : 0 < t) : Tendsto (fun k => 1/(t+eps k)) atTop (𝓝 (1/t)) := by
    apply tendsto_const_nhds.div _ ht.ne'
    simpa only [add_zero] using eps_lim.const_add t
  have hc := (Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by simp)
  have hl := ((hc.tendsto _).comp (logdiff_limit ha hb)).mul
    (((hrec b hb).mul_const (B n)).sub ((hrec a ha).mul_const (A n)))
  have hz : deriv Real.smoothTransition (Real.log b - Real.log a) * (1/b*B n-1/a*A n)=0 := by
    rcases lt_or_ge a b with hab|hab
    · have he := congrArg (fun L : Plane →L[ℝ] ℝ => L n) (h hab)
      change a*B n = b*A n at he
      have hh : 1/b*B n=1/a*A n := by
        field_simp
        linarith only [he]
      rw [hh,sub_self,mul_zero]
    · rw [slope_zero (sub_nonpos.mpr (Real.log_le_log hb hab)),zero_mul]
  rw [←hz]
  exact hl

private lemma bounded_ratio_integrable {K : Set Plane} (hK : IsCompact K) {u v : Plane → ℝ}
    (hu : Measurable u) (hv : Measurable v) (hu0 : ∀ᵐ x, x∉K → u x=0)
    (hv0 : ∀ᵐ x, x∉K → v x=0) : Integrable (ratioTest u v) := by
  have hm : Measurable (ratioTest u v) := Real.smoothTransition.continuous.measurable.comp
    (hv.log.sub hu.log)
  have hI : IntegrableOn (ratioTest u v) K := by
    apply (integrableOn_const (C := (1:ℝ)) hK.measure_lt_top.ne).mono' hm.aestronglyMeasurable
    filter_upwards with x
    exact (Real.norm_of_nonneg (Real.smoothTransition.nonneg _)).le.trans (Real.smoothTransition.le_one _)
  apply hI.integrable_of_ae_notMem_eq_zero
  filter_upwards [hu0,hv0] with x hx hy ho
  simp [ratioTest,hx ho,hy ho]

theorem constant_of_picone {p : ℝ} (hp : 1 ≤ p) {K O : Set Plane} (hK : IsCompact K)
    (hOK : O ⊆ K) (hO : IsOpen O) (hcv : Convex ℝ O) {u v : Plane → ℝ}
    {G H : Plane → Plane →L[ℝ] ℝ} (hzu : ZeroTraceTrial K p u G) (hzv : ZeroTraceTrial K p v H)
    (hu : Measurable u) (hv : Measurable v) (hG : Measurable G) (hH : Measurable H)
    (hpos : ∀ᵐ x, x∈O → 0<u x ∧ 0<v x)
    (hi : ∀ S ⊆ O, IsCompact S → IntegrableOn (fun x => ‖G x‖/u x) S ∧
      IntegrableOn (fun x => ‖H x‖/v x) S)
    (he : ∀ᵐ x, x∈O → u x < v x → u x • H x = v x • G x) :
    ∃ c : ℝ, ∀ᵐ x, x∈O → ratioTest u v x=c := by
  have hp0 := zero_lt_one.trans_le hp
  have ho {w : Plane → ℝ} {A : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p w A) :
      ∀ᵐ x, x∉K → w x=0 := (GroundStatePositivity.zero_off_interior hp0 hK hz).mono
        (fun _ h hn => h (fun hh => hn (interior_subset hh)))
  apply DistributionConstant.ae_constant_of_test_derivative_zero hO hcv
    (bounded_ratio_integrable hK hu hv (ho hzu) (ho hzv))
  intro ψ hψ hs n
  let S := tsupport ψ
  have hS : IsCompact S := hK.of_isClosed_subset (isClosed_tsupport _) (hs.trans hOK)
  have hcψ : HasCompactSupport ψ := hS
  have hPs : ∀ᵐ x ∂volume.restrict S, 0<u x ∧ 0<v x :=
    (ae_restrict_of_ae hpos).and (ae_restrict_mem hS.measurableSet) |>.mono
      (fun _ h => h.1 (hs h.2))
  let A (x : Plane) := fderiv ℝ ψ x n
  have hA : Continuous A := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hAc : HasCompactSupport A := hcψ.fderiv_apply ℝ n
  have hA0 {x : Plane} (hx : x∉S) : A x=0 := by
    change fderiv ℝ ψ x n=0
    rw [fderiv_of_notMem_tsupport ℝ hx]
    rfl
  obtain ⟨B,hB⟩ := slope_bound
  let χ := Real.smoothTransition
  let T (k : ℕ) (x : Plane) := logShift (eps k) (v x)-logShift (eps k) (u x)
  have hmT k : Measurable (T k) :=
    let h := (logShift_smooth (eps_pos k)).continuous.measurable
    (h.comp hv).sub (h.comp hu)
  have hh {w : Plane → ℝ} {J : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p w J) (k : ℕ) :=
    hz.smooth_comp hK hp (logShift_smooth (eps_pos k)) (logShift_zero (eps_pos k))
      (C := ⟨1/(eps k/2),by have := eps_pos k; positivity⟩) (logShift_deriv_bound (eps_pos k))
  let Q (k : ℕ) (x : Plane) := ψ x*(deriv χ (T k x)*
    (1/(v x+eps k)*H x n - 1/(u x+eps k)*G x n))
  have hχc : Continuous χ := Real.smoothTransition.continuous
  have hdχ : Continuous (deriv χ) := (Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by simp)
  have hident (k : ℕ) : (∫ x in S, Q k x) = -(∫ x in S, A x* χ (T k x)) := by
    have hw := ((hh hzv k).sub hK hp (hh hzu k)).smooth_comp hK hp Real.smoothTransition.contDiff
      Real.smoothTransition.zero hB
    have hid := weak_integration_by_parts hp hK hw hψ hcψ n
    let W (x : Plane) := ψ x*(deriv χ (T k x)*
      (deriv (logShift (eps k)) (v x)*H x n - deriv (logShift (eps k)) (u x)*G x n))
    change (∫ x, W x) = -(∫ x, A x*χ (T k x)) at hid
    rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
          (fun x hx => show W x=0 by simp [W,image_eq_zero_of_notMem_tsupport hx]),
        ←setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
          (fun x hx => show A x*χ (T k x)=0 by rw [hA0 hx,zero_mul])] at hid
    refine Eq.trans (integral_congr_ae ?_) hid
    filter_upwards [hPs] with x hx
    simp only [Q,W,(logShift_formula (eps_pos k) hx.1.le).2,(logShift_formula (eps_pos k) hx.2.le).2]
  have hlimA : Tendsto (fun k => ∫ x in S, A x*χ (T k x)) atTop
      (𝓝 (∫ x in S, A x*ratioTest u v x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖A x‖)
    · exact fun k => (hA.measurable.mul (hχc.measurable.comp (hmT k))).aestronglyMeasurable
    · exact (hA.integrable_of_hasCompactSupport hAc).norm.integrableOn
    · intro k
      filter_upwards with x
      rw [norm_mul,Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.smoothTransition.le_one _)
    · filter_upwards [hPs] with x hx
      exact ((hχc.tendsto _).comp (logdiff_limit hx.1 hx.2)).const_mul (A x)
  obtain ⟨C,hC⟩ := hcψ.exists_bound_of_continuous hψ.continuous
  have hC0 := (norm_nonneg _).trans (hC 0)
  have hQB : Tendsto (fun k => ∫ x in S, Q k x) atTop (𝓝 0) := by
    have hEv (g : Plane → Plane →L[ℝ] ℝ) (hg : Measurable g) : Measurable (fun x => g x n) :=
      (ContinuousLinearMap.apply ℝ ℝ n).continuous.measurable.comp hg
    have hL := hi S hs hS
    have ht := tendsto_integral_of_dominated_convergence
      (fun x => (C*B)*‖n‖*(‖H x‖/v x+‖G x‖/u x)) (F := Q) (f := fun _ => (0:ℝ)) (μ := volume.restrict S)
      (fun k => (hψ.continuous.measurable.mul ((hdχ.measurable.comp (hmT k)).mul
        (((measurable_const.div (hv.add measurable_const)).mul (hEv H hH)).sub
          ((measurable_const.div (hu.add measurable_const)).mul (hEv G hG))))).aestronglyMeasurable)
      ((hL.2.add hL.1).const_mul _) (fun k => ?_) ?_
    · simpa only [integral_zero] using ht
    · filter_upwards [hPs] with x hx
      change ‖ψ x*(deriv χ (T k x)*_)‖ ≤ _
      rw [norm_mul,norm_mul,←mul_assoc]
      have hb := (norm_sub_le _ _).trans (add_le_add (dir_bound (H x) n hx.2 (eps_pos k))
        (dir_bound (G x) n hx.1 (eps_pos k)))
      exact (mul_le_mul (mul_le_mul (hC x) (hB _) (norm_nonneg _) hC0) hb (norm_nonneg _)
        (mul_nonneg hC0 B.coe_nonneg)).trans_eq (by ring)
    · filter_upwards [hPs,ae_restrict_mem hS.measurableSet,ae_restrict_of_ae he] with x hx hxs hh'
      simpa only [mul_zero] using (dir_limit hx.1 hx.2 (G x) (H x) (hh' (hs hxs)) n).const_mul (ψ x)
  have hval := tendsto_nhds_unique (hQB.congr hident) hlimA.neg
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
    (fun x hx => show A x*ratioTest u v x=0 by rw [hA0 hx,zero_mul])]
  change (∫ x in S, A x*ratioTest u v x)=0
  linarith

end BlaschkeLebesgue.LogRatioRigidity

end

section

open Set Filter Function MeasureTheory Metric Topology

open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.ComparisonCells

open BlaschkeLebesgue.CircleReflection BlaschkeLebesgue.Caps

namespace BlaschkeLebesgue.MixedBoundaryTests.Cell

variable {K : Set Plane} (D : Cell K)

def fullRegion : Set Plane := {x | 0<D.X 0 x ∧ 0<D.X 1 x} ∩ ball D.c 1

theorem fullRegion_open : IsOpen D.fullRegion :=
  ((isOpen_lt continuous_const (D.smooth_X 0).continuous).inter
    (isOpen_lt continuous_const (D.smooth_X 1).continuous)).inter isOpen_ball

private theorem bary_X {s t : ℝ} (hst : s+t=1) (x y : Plane) (i : Fin 2) :
    D.X i (s • x+t • y) = s*D.X i x+t*D.X i y := by
  have he : s • x+t • y-D.q=s • (x-D.q)+t • (y-D.q) := by
    calc
      _ = s • x+t • y-(s+t) • D.q := by rw [hst,one_smul]
      _ = _ := by rw [add_smul,smul_sub,smul_sub]; abel
  simp only [X,he,map_add,map_smul,smul_eq_mul]

theorem fullRegion_convex : Convex ℝ D.fullRegion := by
  apply Convex.inter _ (convex_ball _ _)
  intro x hx y hy s t hs ht hst
  have hp (i : Fin 2) (hx : 0<D.X i x) (hy : 0<D.X i y) : 0<D.X i (s • x+t • y) := by
    rw [D.bary_X hst]
    rcases hs.eq_or_lt with he|h
    · have ht1 : t=1 := by linarith
      simp [←he,ht1,hy]
    · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg ht hy.le)
  exact ⟨hp 0 hx.1 hy.1,hp 1 hx.2 hy.2⟩

theorem region_convex (i : Fin 2) : Convex ℝ (D.region i) := by
  apply Convex.inter _ (convex_ball _ _)
  intro x hx y hy s t hs ht hst
  change (0 < D.X i _ ∧ D.X i _ < D.X (1-i) _)
  rw [D.bary_X hst,D.bary_X hst]
  change (0 < D.X i x ∧ D.X i x < D.X (1-i) x) at hx
  change (0 < D.X i y ∧ D.X i y < D.X (1-i) y) at hy
  rcases hs.eq_or_lt with he|h
  · have ht1 : t=1 := by linarith
    simpa only [←he,ht1,zero_mul,one_mul,zero_add] using hy
  · exact ⟨add_pos_of_pos_of_nonneg (mul_pos h hx.1) (mul_nonneg ht hy.1.le),
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2 h) (mul_le_mul_of_nonneg_left hy.2.le ht)⟩

theorem region_subset_full : D.region 0 ⊆ D.fullRegion :=
  fun _ hx => ⟨⟨hx.1.1,hx.1.1.trans hx.1.2⟩,hx.2⟩

theorem fullRegion_interior : D.fullRegion ⊆ interior K := fun x hx =>
  D.cone_inside ⟨⟨_,_,hx.1.1.le,hx.1.2.le,coord_expansion D.independent x⟩,hx.2⟩

theorem reflects_full : MapsTo D.E D.fullRegion D.fullRegion := by
  intro x hx
  have hc := coeff_reflection D.independent D.fixed_q x
  change D.X 0 (D.E x)=D.X 1 x ∧ D.X 1 (D.E x)=D.X 0 x at hc
  exact ⟨⟨hc.1 ▸ hx.1.2,hc.2 ▸ hx.1.1⟩,(D.disk_reflected x).mpr hx.2⟩

theorem full_split {x : Plane} (hx : x∈D.fullRegion) :
    x∈D.region 0 ∨ D.E x∈D.region 0 ∨ D.E x=x := by
  rcases lt_trichotomy (D.X 0 x) (D.X 1 x) with h|h|h
  · exact Or.inl ⟨⟨hx.1.1,h⟩,hx.2⟩
  · exact Or.inr (Or.inr (coeff_equal_fixed D.independent D.fixed_q h))
  · apply Or.inr (Or.inl _)
    exact (D.reflected_region 1 x).mpr ⟨⟨hx.1.2,h⟩,hx.2⟩

private lemma extend_trial {p : ℝ} {L : Set Plane} (hs : K ⊆ L) {u : Plane → ℝ}
    {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G) : ZeroTraceTrial L p u G := by
  obtain ⟨hm,hG,f,hf,h1,h2⟩ := hz
  exact ⟨hm,hG,f,fun i => ⟨(hf i).1,(hf i).2.trans (interior_mono hs)⟩,h1,h2⟩

theorem reflected_trial (hK : IsCompact K) {p : ℝ} {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ}
    (hz : ZeroTraceTrial K p u G) : ZeroTraceTrial (D.E ⁻¹' K) p (u ∘ D.E) (reflectedG D.E G) := by
  obtain ⟨hm,hg,f,hf,hu,hG⟩ := hz
  have hc i : HasCompactSupport (f i) := hK.of_isClosed_subset (isClosed_tsupport _) ((hf i).2.trans interior_subset)
  have hv := Strong.rigid (e := D.E) (show Strong p f u from
    ⟨fun i => (hf i).1.continuous.memLp_of_hasCompactSupport (hc i),hm,hu⟩)
  have hgrad := strong_reflectedG (e := D.E) (show Strong p (fun i => fderiv ℝ (f i)) G from
    ⟨fun i => ((hf i).1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport ((hc i).fderiv ℝ),hg,hG⟩)
  have hd i : fderiv ℝ (f i ∘ D.E)=reflectedG D.E (fderiv ℝ (f i)) := by
    funext x
    exact (((hf i).1.differentiable (by simp) _).hasFDerivAt.comp x D.E.toAffineIsometry.toContinuousAffineMap.hasFDerivAt).fderiv
  refine ⟨hv.mem,hgrad.mem,fun i => f i ∘ D.E,fun i => ⟨(hf i).1.comp D.E.toAffineIsometry.toContinuousAffineMap.contDiff,?_⟩,hv.lim,?_⟩
  · change tsupport (f i ∘ D.E.toHomeomorph) ⊆ interior (D.E.toHomeomorph ⁻¹' K)
    rw [tsupport_comp_eq_preimage,←D.E.toHomeomorph.preimage_interior]
    exact preimage_mono (hf i).2
  · simpa only [hd] using hgrad.lim

theorem paired_trials (hK : IsCompact K) {p : ℝ} {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ}
    (hz : ZeroTraceTrial K p u G) :
    let J := K ∪ D.E ⁻¹' K
    IsCompact J ∧ ZeroTraceTrial J p u G ∧ ZeroTraceTrial J p (u ∘ D.E) (reflectedG D.E G) :=
  ⟨hK.union (D.E.toHomeomorph.isCompact_preimage.mpr hK),
   extend_trial subset_union_left hz,extend_trial subset_union_right (D.reflected_trial hK hz)⟩

end BlaschkeLebesgue.MixedBoundaryTests.Cell

end

section

open Set Filter Function MeasureTheory Metric Topology

open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.ComparisonCells

open BlaschkeLebesgue.CircleReflection BlaschkeLebesgue.Caps BlaschkeLebesgue.LogRatioRigidity

namespace BlaschkeLebesgue.MixedBoundaryTests.Cell

variable {K : Set Plane} (D : Cell K)

private lemma local_log_L1 {p : ℝ} (hp : 1<p) (hK : IsCompact K) (hc : Convex ℝ K)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (hu : Measurable u) (hG : Measurable G) (hnn : ∀ᵐ x, 0≤u x) (hm : 0<∫ x, |u x|^p)
    (he : (∫ x, ‖G x‖^p)=firstEigenvalue K p*(∫ x, |u x|^p))
    {S : Set Plane} (hS : IsCompact S) (hs : S ⊆ interior K) :
    IntegrableOn (fun x => ‖G x‖/u x) S := by
  have h := GroundStatePositivity.local_log_gradient_integrable hp hK hc hz hu hG hnn hm he hS hs
  have hone : IntegrableOn (fun _ : Plane => (1:ℝ)) S := integrableOn_const hS.measure_lt_top.ne
  apply (hone.add h).mono' (hG.norm.div hu).aestronglyMeasurable
  filter_upwards [ae_restrict_of_ae hnn] with x hx
  let z := ‖G x‖/u x
  have h0 : 0≤z := div_nonneg (norm_nonneg _) hx
  change ‖z‖≤1+z^p
  rw [Real.norm_of_nonneg h0]
  rcases le_total z 1 with hl|hl
  · linarith [Real.rpow_nonneg h0 p]
  · have hh := Real.rpow_le_rpow_of_exponent_le hl hp.le
    rw [Real.rpow_one] at hh
    linarith

private lemma test_zero_iff {u v : Plane→ℝ} {x : Plane} (h : 0<u x ∧ 0<v x) :
    ratioTest u v x=0 ↔ v x≤u x := by
  rw [ratioTest,Real.smoothTransition.zero_iff_nonpos,sub_nonpos,Real.log_le_log_iff h.2 h.1]

theorem ground_state_order_of_picone {p : ℝ} (hp : 1<p) (hK : IsCompact K) (hc : Convex ℝ K)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (hu : Measurable u) (hG : Measurable G) (hnn : ∀ᵐ x, 0≤u x) (hm : 0<∫ x, |u x|^p)
    (he : (∫ x, ‖G x‖^p)=firstEigenvalue K p*(∫ x, |u x|^p))
    (hPic : ∀ᵐ x, x∈D.region 0 → u x<u (D.E x) →
      u x • reflectedG D.E G x=u (D.E x) • G x) :
    ∀ᵐ x, x∈D.region 0 → u (D.E x)≤u x := by
  let W := D.fullRegion
  let F := D.region 0
  let v := u ∘ D.E
  let H := reflectedG D.E G
  obtain ⟨hJ,huJ,hvJ⟩ := D.paired_trials hK hz
  have hv : Measurable v := hu.comp D.E.continuous.measurable
  have hH : Measurable H :=
    ((ContinuousLinearMap.compL ℝ Plane Plane ℝ).flip D.E.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap).continuous.measurable.comp
      (hG.comp D.E.continuous.measurable)
  have hpos := GroundStatePositivity.positive_ae_interior hp hK hc hz hu hG hnn hm he
  have hmap := (rigid_measurePreserving D.E).quasiMeasurePreserving.tendsto_ae
  have hpW : ∀ᵐ x, x∈W → 0<u x ∧ 0<v x := by
    filter_upwards [hpos,hmap.eventually hpos] with x hx hy h
    exact ⟨hx (D.fullRegion_interior h),hy (D.fullRegion_interior (D.reflects_full h))⟩
  have hL {S : Set Plane} (hS : IsCompact S) (hs : S⊆W) :
      IntegrableOn (fun x => ‖G x‖/u x) S ∧ IntegrableOn (fun x => ‖H x‖/v x) S := by
    have hi {T : Set Plane} (hT : IsCompact T) (ht : T ⊆ interior K) := local_log_L1 hp hK hc hz hu hG hnn hm he hT ht
    refine ⟨hi hS (hs.trans D.fullRegion_interior),?_⟩
    have hR := (rigid_measurePreserving D.E).restrict_image_emb D.E.toHomeomorph.measurableEmbedding S
    have hi' := hi (hS.image D.E.continuous) (image_subset_iff.mpr
      (fun _ hx => D.fullRegion_interior (D.reflects_full (hs hx))))
    have hh := hR.integrable_comp_of_integrable hi'
    have hn (x : Plane) : ‖H x‖=‖G (D.E x)‖ :=
      ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ _
    change Integrable (fun x => ‖H x‖/v x) (volume.restrict S)
    simp_rw [hn]
    exact hh
  have hconst {O : Set Plane} (hO : IsOpen O) (hcv : Convex ℝ O) (hs : O⊆W)
      (hEq : ∀ᵐ x, x∈O → u x<v x → u x • H x=v x • G x) :
      ∃ c : ℝ, ∀ᵐ x, x∈O → ratioTest u v x=c :=
    constant_of_picone hp.le hJ (hs.trans (D.fullRegion_interior.trans (interior_subset.trans subset_union_left)))
      hO hcv huJ hvJ hu hv hG hH (hpW.mono fun _ h hx => h (hs hx))
      (fun _ hS hS' => hL hS' (hS.trans hs)) hEq
  obtain ⟨c,hcF⟩ := hconst (D.open_region 0) (D.region_convex 0) D.region_subset_full hPic
  by_cases h0 : c=0
  · filter_upwards [hcF,hpW] with x hx hy h
    exact (test_zero_iff (hy (D.region_subset_full h))).mp ((hx h).trans h0)
  have hstrict : ∀ᵐ x, x∈F → u x<v x := by
    filter_upwards [hcF,hpW] with x hx hy h
    exact lt_of_not_ge (fun hn => h0 ((hx h).symm.trans ((test_zero_iff (hy (D.region_subset_full h))).mpr hn)))
  have hInv (x : Plane) : D.E (D.E x)=x := bisect_involutive _ _ x
  have hEqW : ∀ᵐ x, x∈W → u x<v x → u x • H x=v x • G x := by
    filter_upwards [hPic,hmap.eventually hstrict] with x hx hy hw hlt
    rcases D.full_split hw with h|h|h
    · exact hx h hlt
    · have hback := hy h
      change u (D.E x)<u (D.E (D.E x)) at hback
      rw [hInv] at hback
      exact False.elim ((not_lt_of_ge hlt.le) hback)
    · change u x<u (D.E x) at hlt
      exact False.elim ((lt_irrefl _) (h ▸ hlt))
  obtain ⟨d,hd⟩ := hconst D.fullRegion_open D.fullRegion_convex (Subset.rfl) hEqW
  filter_upwards [hd,hmap.eventually hd,hpW,hmap.eventually hpW,hstrict] with x hx hr hp1 hp2 h hF
  have hw := D.region_subset_full hF
  have hw' := D.reflects_full hw
  have heq : ratioTest u v (D.E x)=0 := by
    apply (test_zero_iff (hp2 hw')).mpr
    change u (D.E (D.E x))≤u (D.E x)
    rw [hInv]
    exact (h hF).le
  exact (test_zero_iff (hp1 hw)).mp ((hx hw).trans ((hr hw').symm.trans heq))

end BlaschkeLebesgue.MixedBoundaryTests.Cell

end

section

open Set Filter MeasureTheory Function

open scoped Topology ENNReal NNReal ContDiff

open OMA.S_arxiv_2011_07244

namespace BlaschkeLebesgue.ShapeVariation

theorem smooth_exponent_gain {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : Plane → ℝ, ContDiff ℝ ∞ f → tsupport f ⊆ K →
      eLpNorm f (ENNReal.ofReal (2*p)) volume ≤ C*eLpNorm (fderiv ℝ f) (ENNReal.ofReal p) volume := by
  have hp0 := zero_lt_one.trans hp
  let a : ℝ≥0 := ⟨2*p/(p+1),by positivity⟩
  let b : ℝ≥0 := ⟨2*p,by positivity⟩
  have ha : 1 ≤ a := by
    change 1 ≤ 2*p/(p+1)
    rw [le_div_iff₀ (by positivity)]; linarith
  have ha2 : a < Module.finrank ℝ Plane := by
    rw [finrank_euclideanSpace_fin]
    change 2*p/(p+1) < 2
    rw [div_lt_iff₀ (by positivity)]; linarith
  have hab : (a:ℝ)⁻¹-(Module.finrank ℝ Plane:ℝ)⁻¹ ≤ (b:ℝ)⁻¹ := by
    rw [finrank_euclideanSpace_fin]
    change (2*p/(p+1))⁻¹-(2:ℝ)⁻¹ ≤ (2*p)⁻¹
    apply le_of_eq
    field_simp
    ring
  have hap : (a:ℝ) ≤ p := by
    change 2*p/(p+1) ≤ p
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hp0.le (sub_nonneg.mpr hp.le)]
  let t := 1/(a:ℝ)-1/p
  have ht : 0 ≤ t := sub_nonneg.mpr (one_div_le_one_div_of_le (by exact_mod_cast zero_lt_one.trans_le ha) hap)
  let W : ℝ≥0∞ := volume K ^ t
  have hW : W ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ht hK.measure_lt_top.ne
  let C : ℝ≥0∞ := eLpNormLESNormFDerivOfLeConst ℝ volume K a b
  refine ⟨C*W,ENNReal.mul_ne_top ENNReal.coe_ne_top hW,fun f hf hs => ?_⟩
  have hi := eLpNorm_le_eLpNorm_fderiv_of_le volume (hf.of_le (by simp)) (subset_closure.trans hs)
    ha ha2 hab hK.isBounded
  have hs' : support (fderiv ℝ f) ⊆ K := subset_closure.trans ((tsupport_fderiv_subset ℝ).trans hs)
  have haeq : (a:ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hap
  have hD := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict K) haeq
    ((hf.continuous_fderiv (by simp)).aestronglyMeasurable)
  rw [eLpNorm_restrict_eq_of_support_subset (f := fderiv ℝ f) (s := K) (μ := volume) (p := (a:ℝ≥0∞)) hs',
    eLpNorm_restrict_eq_of_support_subset (f := fderiv ℝ f) (s := K) (μ := volume) (p := ENNReal.ofReal p) hs',
    Measure.restrict_apply_univ,ENNReal.coe_toReal,ENNReal.toReal_ofReal hp0.le] at hD
  calc
    _ = eLpNorm f (b:ℝ≥0∞) volume := by rw [show 2*p = (b:ℝ) from rfl,ENNReal.ofReal_coe_nnreal]
    _ ≤ C*eLpNorm (fderiv ℝ f) (a:ℝ≥0∞) volume := hi
    _ ≤ C*(eLpNorm (fderiv ℝ f) (ENNReal.ofReal p) volume*W) := mul_le_mul_right hD _
    _ = _ := by ac_rfl

theorem zeroTrace_exponent_gain {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : Plane → ℝ) (G : Plane → Plane →L[ℝ] ℝ), ZeroTraceTrial K p u G →
      eLpNorm u (ENNReal.ofReal (2*p)) volume ≤ C*eLpNorm G (ENNReal.ofReal p) volume := by
  have hp0 := zero_lt_one.trans hp
  have hq : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp.le
  obtain ⟨C,hC,h⟩ := smooth_exponent_gain hK hp
  refine ⟨C,hC,fun u G hz => ?_⟩
  obtain ⟨hm,hG,f,hf,hfl,hgl⟩ := hz
  have hc (n : ℕ) : HasCompactSupport (f n) := hK.of_isClosed_subset (isClosed_tsupport _)
    ((hf n).2.trans interior_subset)
  have hfm (n : ℕ) : MemLp (f n) (ENNReal.ofReal p) volume :=
    (hf n).1.continuous.memLp_of_hasCompactSupport (hc n)
  obtain ⟨σ,hσ,ht⟩ := SymmetricMinimizers.exists_ae_subseq hp0 hfm hm hfl
  have hgm (n : ℕ) : MemLp (fderiv ℝ (f n)) (ENNReal.ofReal p) volume :=
    ((hf n).1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport ((hc n).fderiv ℝ)
  have hnorm : Tendsto (fun n => lpNorm (fderiv ℝ (f n)) (ENNReal.ofReal p) volume)
      atTop (𝓝 (lpNorm G (ENNReal.ofReal p) volume)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) _ hgl
    intro n
    rw [Real.norm_eq_abs,abs_le]
    constructor
    · linarith [lpNorm_le_lpNorm_add_lpNorm_sub (f := G) (hgm n) hq]
    · linarith [lpNorm_le_lpNorm_add_lpNorm_sub' (f := fderiv ℝ (f n)) hG hq]
  have helim : Tendsto (fun n => eLpNorm (fderiv ℝ (f n)) (ENNReal.ofReal p) volume) atTop
      (𝓝 (eLpNorm G (ENNReal.ofReal p) volume)) := by
    have hconv := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm
    rw [←toReal_eLpNorm hG.1,ENNReal.ofReal_toReal hG.eLpNorm_ne_top] at hconv
    exact hconv.congr fun n => by
      change ENNReal.ofReal (lpNorm _ _ _) = _
      rw [←toReal_eLpNorm (hgm n).1,ENNReal.ofReal_toReal (hgm n).eLpNorm_ne_top]
  have hleft := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ENNReal.ofReal (2*p)) (μ := volume)
    (fun n => (hfm (σ n)).1) u ht
  apply hleft.trans
  have hbound := liminf_le_liminf (f := atTop) (Eventually.of_forall fun n => h (f (σ n)) (hf _).1 ((hf _).2.trans interior_subset))
  apply hbound.trans
  exact le_of_eq ((ENNReal.Tendsto.const_mul (helim.comp hσ.tendsto_atTop) (Or.inr hC)).liminf_eq)

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Filter MeasureTheory Function

open scoped Topology ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.GroundStateConvexity BlaschkeLebesgue.Polarization

namespace BlaschkeLebesgue.ShapeVariation

private theorem power_two {p a : ℝ} (hp : 1 < p) (ha : 0 ≤ a) :
    a^(p-2)*a^2 = a^p := by
  obtain rfl | hpos := ha.eq_or_lt
  · simp [Real.zero_rpow (zero_lt_one.trans hp).ne']
  rw [←Real.rpow_two,←Real.rpow_add hpos]
  congr 1
  ring

theorem ground_scalar_identity {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1 < p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (hu : Measurable u) (hg : Measurable G)
    (he : (∫ x, ‖G x‖^p) = firstEigenvalue K p*(∫ x, |u x|^p))
    {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (h0 : F 0 = 0) {C : ℝ≥0} (hb : ∀ t, ‖deriv F t‖ ≤ C) :
    (∫ x, deriv F (u x)*‖G x‖^p) = firstEigenvalue K p*(∫ x, |u x|^(p-2)*(u x*F (u x))) := by
  have h := ground_state_weak_equation hK hp hz (hz.smooth_comp hK hp.le hF h0 hb) hu
    (hF.continuous.measurable.comp hu) hg (((hF.continuous_deriv (by simp)).measurable.comp hu).smul hg) he
  simp only [comp_apply] at h
  convert h using 1
  apply integral_congr_ae (.of_forall fun x => ?_)
  simp only [map_smul,real_inner_smul_right,real_inner_self_eq_norm_sq,LinearIsometryEquiv.norm_map]
  linarith only [mul_assoc (‖G x‖^(p-2)) (deriv F (u x)) (‖G x‖^2),
    show ‖G x‖^(p-2)*(deriv F (u x)*‖G x‖^2) = deriv F (u x)*‖G x‖^p by
      rw [mul_left_comm,power_two hp (norm_nonneg _)]]

noncomputable def tailMass (p k : ℝ) (u : Plane → ℝ) : ℝ :=
  ∫ x in {x | k < u x}, ‖u x‖^p

theorem tail_energy {K : Set Plane} (hK : IsCompact K) {p k ε : ℝ} (hp : 1 < p) (hk : 0 ≤ k) (hε : 0 < ε)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (hu : Measurable u) (hg : Measurable G) (hn : ∀ᵐ x, 0 ≤ u x) (hlam : 0 ≤ firstEigenvalue K p)
    (he : (∫ x, ‖G x‖^p) = firstEigenvalue K p*(∫ x, |u x|^p)) :
    (∫ x, ‖rise ε (u x-k) • G x‖^p) ≤ firstEigenvalue K p*tailMass p k u := by
  let F (t : ℝ) := clip ε (t-k)
  let a (x : Plane) := rise ε (u x-k)
  have hD (t : ℝ) : deriv F t = rise ε (t-k) := by
    simpa only [F,Function.comp_def,id_eq,mul_one] using ((clip_deriv ε (t-k)).comp t ((hasDerivAt_id t).sub_const k)).deriv
  have hF : ContDiff ℝ ∞ F := (smooth_clip ε).comp (contDiff_id.sub contDiff_const)
  have h0 : F 0 = 0 := clip_zero hε (by linarith)
  have hpos (t : ℝ) : 0 ≤ rise ε t := Real.smoothTransition.nonneg _
  have hle (t : ℝ) : rise ε t ≤ 1 := Real.smoothTransition.le_one _
  have hb (t : ℝ) : ‖deriv F t‖ ≤ (1:ℝ≥0) := by rw [hD,Real.norm_of_nonneg (hpos _)]; exact hle _
  have hEq := ground_scalar_identity hK hp hz hu hg he hF h0 hb
  simp only [hD] at hEq
  let E (x : Plane) := ‖G x‖^p
  let T := {x | k < u x}
  let B (x : Plane) := |u x|^(p-2)*(u x*F (u x))
  have hT : MeasurableSet T := measurableSet_lt measurable_const hu
  have hint := energy_integrable (zero_lt_one.trans hp) hz.2.1
  have hmi := energy_integrable (zero_lt_one.trans hp) hz.1
  have hm : Measurable a := (smooth_rise ε).continuous.measurable.comp (hu.sub measurable_const)
  have hme : Integrable (fun x => a x*E x) := hint.bdd_mul hm.aestronglyMeasurable
    (.of_forall fun x => by change ‖rise ε (u x-k)‖ ≤ 1; rw [Real.norm_of_nonneg (hpos _)]; exact hle _)
  have hbound (t : ℝ) (ht : 0 ≤ t) : 0 ≤ |t|^(p-2)*(t*F t) ∧
      |t|^(p-2)*(t*F t) ≤ (if k<t then ‖t‖^p else 0) := by
    have h := clip_bounds hε (t-k)
    refine ⟨mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (mul_nonneg ht h.1),?_⟩
    by_cases hx : k<t
    · rw [if_pos hx,abs_of_nonneg ht,Real.norm_of_nonneg ht,←power_two hp ht,sq]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht _)
      apply mul_le_mul_of_nonneg_left _ ht
      exact h.2.1.trans (max_le ht (sub_le_self _ hk))
    · simp only [F,clip_zero hε (show t-k ≤ ε by linarith [le_of_not_gt hx]),mul_zero,if_neg hx,le_refl]
  have hBind := hmi.indicator hT
  have hB : Integrable B := hBind.mono' (((hu.abs.pow_const _).mul (hu.mul (hF.continuous.measurable.comp hu))).aestronglyMeasurable) (by
    filter_upwards [hn] with x hx
    rw [Real.norm_of_nonneg (hbound _ hx).1]
    exact (hbound _ hx).2)
  have hi : Integrable (fun x => ‖a x • G x‖^p) := hme.mono'
    (((hm.smul hg).norm.pow_const p).aestronglyMeasurable)
    (.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),norm_smul,
        Real.norm_of_nonneg (hpos _),Real.mul_rpow (hpos _) (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_le_one (hpos _) (hle _) hp.le) (Real.rpow_nonneg (norm_nonneg _) _))
  calc
    _ ≤ ∫ x, a x*E x := integral_mono hi hme fun x => by
      rw [norm_smul,Real.norm_of_nonneg (hpos _),Real.mul_rpow (hpos _) (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_le_one (hpos _) (hle _) hp.le) (Real.rpow_nonneg (norm_nonneg _) _)
    _ = firstEigenvalue K p*(∫ x, B x) := hEq
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hlam
      rw [tailMass,←integral_indicator hT]
      exact integral_mono_ae hB hBind (hn.mono fun x hx => (hbound _ hx).2)

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Filter MeasureTheory Function

open scoped Topology ENNReal NNReal ContDiff

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.GroundStateConvexity BlaschkeLebesgue.Polarization

namespace BlaschkeLebesgue.ShapeVariation

theorem truncation_gain {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1 < p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (hu : Measurable u) (hg : Measurable G) (hn : ∀ᵐ x, 0 ≤ u x) (hlam : 0 ≤ firstEigenvalue K p)
    (he : (∫ x, ‖G x‖^p) = firstEigenvalue K p*(∫ x, |u x|^p)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℝ, 0 ≤ k →
      let w := fun x => max 0 (u x-k)
      MemLp w (ENNReal.ofReal (2*p)) volume ∧ energy (2*p) volume w ≤ (B*tailMass p k u)^2 := by
  have hp0 := zero_lt_one.trans hp
  obtain ⟨C,hC,hSob⟩ := zeroTrace_exponent_gain hK hp
  refine ⟨C.toReal^p*firstEigenvalue K p,mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) hlam,
    fun k hk => ?_⟩
  let A := firstEigenvalue K p*tailMass p k u
  have hA : 0 ≤ A := mul_nonneg hlam (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _)
  let L := A^p⁻¹
  have hL : 0 ≤ L := Real.rpow_nonneg hA _
  have hLp : L^p = A := by
    rw [show L = A^p⁻¹ from rfl,←Real.rpow_mul hA,inv_mul_cancel₀ hp0.ne',Real.rpow_one]
  let ε (j : ℕ) := 1/((j:ℝ)+1)
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  let v (j : ℕ) (x : Plane) := clip (ε j) (u x-k)
  let w (x : Plane) := max 0 (u x-k)
  have hwm : Measurable w := measurable_const.max (hu.sub measurable_const)
  have hvm (j : ℕ) : Measurable (v j) := (smooth_clip _).continuous.measurable.comp (hu.sub measurable_const)
  have bound (j : ℕ) : eLpNorm (v j) (ENNReal.ofReal (2*p)) volume ≤ C*ENNReal.ofReal L := by
    let F (t : ℝ) := clip (ε j) (t-k)
    let H (x : Plane) := rise (ε j) (u x-k) • G x
    have hD (t : ℝ) : deriv F t = rise (ε j) (t-k) := by
      simpa only [F,Function.comp_def,id_eq,mul_one] using
        ((clip_deriv (ε j) (t-k)).comp t ((hasDerivAt_id t).sub_const k)).deriv
    have hs : ContDiff ℝ ∞ F := (smooth_clip _).comp (contDiff_id.sub contDiff_const)
    have h0 : F 0=0 := clip_zero (hε j) (by linarith [hε j])
    have hb (t : ℝ) : ‖deriv F t‖ ≤ (1:ℝ≥0) := by
      rw [hD,rise,Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
    have hv : ZeroTraceTrial K p (v j) H := by
      simpa only [hD,Function.comp_def,F,v,H] using hz.smooth_comp hK hp.le hs h0 hb
    have hH : lpNorm H (ENNReal.ofReal p) volume ≤ L := by
      apply (Real.rpow_le_rpow_iff lpNorm_nonneg hL hp0).mp
      rw [lpNorm_power hp0 hv.2.1.1,hLp]
      exact tail_energy hK hp hk (hε j) hz hu hg hn hlam he
    apply (hSob _ _ hv).trans
    exact mul_le_mul_right (by simpa only [ofReal_lpNorm hv.2.1] using ENNReal.ofReal_le_ofReal hH) C
  have ht (x : Plane) : Tendsto (fun j => v j x) atTop (𝓝 (w x)) := by
    have hlo : Tendsto (fun j => w x-2*ε j) atTop (𝓝 (w x)) := by
      simpa only [mul_zero,sub_zero] using
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2).const_sub (w x)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
      (fun j => (clip_bounds (hε j) _).2.2) (fun j => (clip_bounds (hε j) _).2.1)
  have hle := Lp.eLpNorm_le_of_ae_tendsto (.of_forall bound) (fun j => (hvm j).aestronglyMeasurable) (.of_forall ht)
  have hf : C*ENNReal.ofReal L ≠ ⊤ := ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top
  have hmem : MemLp w (ENNReal.ofReal (2*p)) volume := ⟨hwm.aestronglyMeasurable,hle.trans_lt (lt_top_iff_ne_top.mpr hf)⟩
  refine ⟨hmem,?_⟩
  have hreal := ENNReal.toReal_mono hf hle
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hL,toReal_eLpNorm hmem.1] at hreal
  rw [←lpNorm_power (mul_pos (by norm_num) hp0) hmem.1]
  calc
    _ ≤ (C.toReal*L)^(2*p) := Real.rpow_le_rpow lpNorm_nonneg hreal (by positivity)
    _ = ((C.toReal*L)^p)^2 := by
      rw [show 2*p = p*2 by ring,Real.rpow_mul (mul_nonneg ENNReal.toReal_nonneg hL),Real.rpow_two]
    _ = _ := by rw [Real.mul_rpow ENNReal.toReal_nonneg hL,hLp]; dsimp [A]; ring

theorem mass_level_step {p k l B : ℝ} (hp : 0 < p) (hk : 0 ≤ k) (hl : k < l)
    {u : Plane → ℝ} (hu : MemLp u (ENNReal.ofReal p) volume) (hm : Measurable u)
    (hW : MemLp (fun x => max 0 (u x-k)) (ENNReal.ofReal (2*p)) volume)
    (hbound : energy (2*p) volume (fun x => max 0 (u x-k)) ≤ (B*tailMass p k u)^2) :
    tailMass p l u ≤ (l/(l-k)^2)^p*(B*tailMass p k u)^2 := by
  let c := l/(l-k)^2
  have hl0 : 0 < l := hk.trans_lt hl
  have hc : 0 ≤ c := div_nonneg hl0.le (sq_nonneg _)
  let W (x : Plane) := max 0 (u x-k)
  have hpt (x : Plane) (hx : l < u x) : ‖u x‖^p ≤ c^p*‖W x‖^(2*p) := by
    have hw : W x = u x-k := max_eq_right (sub_nonneg.mpr (hl.trans hx).le)
    have hc' : u x ≤ c*(W x)^2 := by
      rw [hw,show c = l/(l-k)^2 from rfl,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hl))]
      have h1 : u x*(l-k) ≤ l*(u x-k) := by nlinarith [mul_nonneg hk (sub_nonneg.mpr hx.le)]
      have h2 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hl.le)
      have h3 := mul_le_mul_of_nonneg_left (sub_le_sub_right hx.le k) (mul_nonneg hl0.le (sub_nonneg.mpr (hl.trans hx).le))
      nlinarith only [h2,h3]
    rw [Real.norm_of_nonneg (hl0.trans hx).le,Real.norm_of_nonneg (le_max_left ..),
      Real.rpow_mul (le_max_left 0 _) 2 p,Real.rpow_two,←Real.mul_rpow hc (sq_nonneg _)]
    exact Real.rpow_le_rpow (hl0.trans hx).le hc' hp.le
  have hT := measurableSet_lt measurable_const hm (f := fun _ => l)
  have hi := energy_integrable hp hu
  have hwi := energy_integrable (mul_pos (by norm_num) hp) hW
  calc
    _ ≤ ∫ x, c^p*‖W x‖^(2*p) := by
      rw [tailMass,← integral_indicator hT]
      apply integral_mono (hi.indicator hT) (hwi.const_mul _) (fun x => ?_)
      by_cases h : l < u x
      · simpa only [indicator_of_mem (show x ∈ {a | l < u a} from h)] using hpt x h
      · rw [indicator_of_notMem (show x ∉ {a | l < u a} from h)]; positivity
    _ = c^p*energy (2*p) volume W := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hc _)

end BlaschkeLebesgue.ShapeVariation

end

section

open Filter

open scoped Topology

namespace BlaschkeLebesgue.LevelIteration

theorem extinction {p B : ℝ} (hp : 0 < p) (hB : 0 ≤ B) (E : ℝ → ℝ)
    (hn : ∀ t, 0 ≤ E t) (hmono : Antitone E) (hinit : E 0 ≤ 1)
    (hstep : ∀ k l : ℝ, 0 ≤ k → k < l → E l ≤ (l/(l-k)^2)^p*(B*E k)^2) :
    ∃ M : ℝ, 0 < M ∧ E M = 0 := by
  let Q := (4:ℝ)^p
  have hQ : 1 < Q := Real.one_lt_rpow (by norm_num) hp
  have hQ0 := zero_lt_one.trans hQ
  let M := ((B^2+1)*Q^2)^p⁻¹
  have hpos : 0 < (B^2+1)*Q^2 := by positivity
  have hM : 0 < M := Real.rpow_pos_of_pos hpos _
  have hMp : M^p = (B^2+1)*Q^2 := by
    rw [show M=((B^2+1)*Q^2)^p⁻¹ from rfl,←Real.rpow_mul hpos.le,inv_mul_cancel₀ hp.ne',Real.rpow_one]
  let k (j : ℕ) := M*(1-1/(2:ℝ)^j)
  have hk0 (j : ℕ) : 0 ≤ k j := mul_nonneg hM.le (sub_nonneg.mpr
    (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (by norm_num) : (1:ℝ) ≤ 2^j) |>.trans (by norm_num)))
  have hkM (j : ℕ) : k j ≤ M := by
    dsimp [k]; nlinarith [div_nonneg hM.le (show (0:ℝ)≤2^j by positivity),
      mul_nonneg hM.le (show 0 ≤ 1/(2:ℝ)^j by positivity)]
  have hgap (j : ℕ) : k (j+1)-k j = M/(2:ℝ)^(j+1) := by dsimp [k]; rw [pow_succ]; ring
  have hinc (j : ℕ) : k j < k (j+1) := sub_pos.mp ((hgap j).symm ▸ div_pos hM (by positivity))
  have hpow (j : ℕ) : ((4:ℝ)^j)^p = Q^j := by
    rw [←Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num)]
  have hratio (j : ℕ) : (k (j+1)/(k (j+1)-k j)^2)^p ≤ Q^(j+1)/M^p := by
    rw [←hpow,←Real.div_rpow (by positivity) hM.le]
    apply Real.rpow_le_rpow (div_nonneg (hk0 _) (sq_nonneg _)) _ hp.le
    apply (div_le_div_of_nonneg_right (hkM _) (sq_nonneg _)).trans
    rw [hgap]
    have h4 : (4:ℝ)^(j+1) = ((2:ℝ)^(j+1))^2 := by rw [←pow_mul, mul_comm (j+1),pow_mul]; norm_num
    rw [h4,div_pow,div_div_eq_mul_div]
    field_simp
    norm_num
  have hdec (j : ℕ) : E (k j) ≤ 1/Q^j := by
    induction j with
    | zero => simpa [k] using hinit
    | succ j ih =>
      calc
        E (k (j+1)) ≤ _ := hstep _ _ (hk0 _) (hinc j)
        _ ≤ (Q^(j+1)/M^p)*(B*(1/Q^j))^2 := by
          apply mul_le_mul (hratio j) _ (sq_nonneg _) (by positivity)
          exact sq_le_sq' (by nlinarith [mul_nonneg hB (hn (k j)),mul_nonneg hB (show 0 ≤ 1/Q^j by positivity)])
            (mul_le_mul_of_nonneg_left ih hB)
        _ ≤ 1/Q^(j+1) := by
          rw [hMp,pow_succ]
          field_simp
          nlinarith only [sq_nonneg (Q^j*Q)]
  have hlim : Tendsto (fun j : ℕ => 1/Q^j) atTop (𝓝 0) := by
    simpa only [one_div,inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hQ0.le) (inv_lt_one_of_one_lt₀ hQ)
  refine ⟨M,hM,(hn M).antisymm' ?_⟩
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim (fun j => (hmono (hkM j)).trans (hdec j))

end BlaschkeLebesgue.LevelIteration

end

section

open Set Filter Metric MeasureTheory

open scoped ContDiff Topology ENNReal

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.GroundStateConvexity BlaschkeLebesgue.MinimizingTrials

open BlaschkeLebesgue.RellichCompactness

namespace BlaschkeLebesgue.GroundStateSelection

def trialRange (K : Set Plane) (p : ℝ) (P : (Plane → ℝ) → Prop) (a : ℝ) :
    Set (Lp ℝ (ENNReal.ofReal p) (volume : Measure Plane)) :=
  {U | ∃ (f : Plane → ℝ) (hm : MemLp f (ENNReal.ofReal p) volume),
    ContDiff ℝ ∞ f ∧ tsupport f ⊆ interior K ∧ P f ∧ energy p volume f = 1 ∧
    energy p volume (fderiv ℝ f) ≤ a ∧ hm.toLp f = U}

theorem compact_trial_closure {K : Set Plane} (hc : IsCompact K) {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p) (P : (Plane → ℝ) → Prop) (a : ℝ) :
    IsCompact (closure (trialRange K p P a)) := by
  apply IsSeqCompact.isCompact
  intro x hx
  have hn (n : ℕ) : ∃ y ∈ trialRange K p P a, dist (x n) y < 1/((n:ℝ)+1) :=
    Metric.mem_closure_iff.mp (hx n) _ (by positivity)
  choose y hy hdist using hn
  have hymem := hy
  choose f hm hf hs _ hmass he heq using hy
  obtain ⟨U,σ,hσ,ht⟩ := smooth_trials_precompact_toLp hp hc f
    (fun n => (hf n).of_le (by simp)) (fun n => (hs n).trans interior_subset)
    (fun n => (hmass n).le) he hm
  simp only [heq] at ht
  have hxy : Tendsto (fun n => dist (y n) (x n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm _ _).trans_le (hdist n).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨U,isClosed_closure.mem_of_tendsto ht (.of_forall fun n => subset_closure (hymem (σ n))),
    σ,hσ,ht.congr_dist (hxy.comp hσ.tendsto_atTop)⟩

noncomputable def limitSet (K : Set Plane) (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (P : (Plane → ℝ) → Prop) : Set (Lp ℝ (ENNReal.ofReal p) (volume : Measure Plane)) :=
  ⋂ n : ℕ, closure (trialRange K p P (firstEigenvalue K p+1/((n:ℝ)+1)))

private theorem range_mono {K : Set Plane} {p a b : ℝ} {P : (Plane → ℝ) → Prop} (h : a ≤ b) :
    trialRange K p P a ⊆ trialRange K p P b := by
  rintro _ ⟨f,hm,hf,hs,hP,hmass,he,rfl⟩
  exact ⟨f,hm,hf,hs,hP,hmass,he.trans h,rfl⟩

theorem limitSet_compact {K : Set Plane} (hK : IsCompact K) {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p) (P : (Plane → ℝ) → Prop) :
    IsCompact (limitSet K p P) :=
  (compact_trial_closure hK hp P _).of_isClosed_subset (isClosed_iInter fun _ => isClosed_closure)
    (iInter_subset _ 0)

theorem limitSet_nonempty {K : Set Plane} (hK : IsCompact K) {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p) {P : (Plane → ℝ) → Prop}
    (h : ∀ a > firstEigenvalue K p, (trialRange K p P a).Nonempty) :
    (limitSet K p P).Nonempty := by
  apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
  · intro n
    apply closure_mono (range_mono _)
    apply add_le_add_right
    apply one_div_le_one_div_of_le (by positivity)
    norm_num
  · exact fun n => (h _ (lt_add_of_pos_right _ (by positivity))).closure
  · exact compact_trial_closure hK hp P _
  · exact fun _ => isClosed_closure

theorem exists_maximal_value {K : Set Plane} (hK : IsCompact K) {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p) {P : (Plane → ℝ) → Prop}
    (h : ∀ a > firstEigenvalue K p, (trialRange K p P a).Nonempty)
    (F : Lp ℝ (ENNReal.ofReal p) (volume : Measure Plane) → ℝ) (hF : Continuous F) :
    ∃ U ∈ limitSet K p P, ∀ V ∈ limitSet K p P, F V ≤ F U :=
  (limitSet_compact hK hp P).exists_isMaxOn (limitSet_nonempty hK hp h) hF.continuousOn

theorem trials_of_mem {K : Set Plane} (hK : IsCompact K) {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 0 < p) {P : (Plane → ℝ) → Prop}
    {U : Lp ℝ (ENNReal.ofReal p) (volume : Measure Plane)} (hU : U ∈ limitSet K p P) :
    ∃ (f : ℕ → Plane → ℝ) (hm : ∀ n, MemLp (f n) (ENNReal.ofReal p) volume),
      (∀ n, ContDiff ℝ ∞ (f n) ∧ tsupport (f n) ⊆ interior K ∧ P (f n) ∧ energy p volume (f n) = 1) ∧
      Tendsto (fun n => energy p volume (fderiv ℝ (f n))) atTop (𝓝 (firstEigenvalue K p)) ∧
      Tendsto (fun n => (hm n).toLp (f n)) atTop (𝓝 U) := by
  have hn (n : ℕ) := Metric.mem_closure_iff.mp (mem_iInter.mp hU n)
      (1/((n:ℝ)+1)) (by positivity)
  choose y hy hdist using hn
  choose f hm hf hs hP hm1 he heq using hy
  refine ⟨f,hm,fun n => ⟨hf n,hs n,hP n,hm1 n⟩,?_,?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (firstEigenvalue K p)) _ he
    intro n
    simpa only [hm1 n,mul_one] using eigenvalue_mul_mass hK (hf n) (hs n) hp
  · simp only [heq]
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm _ _).trans_le (hdist n).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem mem_of_trials {K : Set Plane} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {P : (Plane → ℝ) → Prop} (f : ℕ → Plane → ℝ) (hm : ∀ n, MemLp (f n) (ENNReal.ofReal p) volume)
    (hf : ∀ n, ContDiff ℝ ∞ (f n) ∧ tsupport (f n) ⊆ interior K ∧ P (f n) ∧ energy p volume (f n) = 1)
    (he : Tendsto (fun n => energy p volume (fderiv ℝ (f n))) atTop (𝓝 (firstEigenvalue K p)))
    {U : Lp ℝ (ENNReal.ofReal p) (volume : Measure Plane)}
    (hU : Tendsto (fun n => (hm n).toLp (f n)) atTop (𝓝 U)) : U ∈ limitSet K p P := by
  apply mem_iInter.mpr
  intro n
  apply isClosed_closure.mem_of_tendsto hU
  filter_upwards [he.eventually_lt_const (lt_add_of_pos_right (firstEigenvalue K p)
    (by positivity : 0 < 1/((n:ℝ)+1)))] with j hj
  exact subset_closure ⟨f j,hm j,(hf j).1,(hf j).2.1,(hf j).2.2.1,(hf j).2.2.2,hj.le,rfl⟩

end BlaschkeLebesgue.GroundStateSelection

end

section

open Set Filter Function MeasureTheory

open scoped RealInnerProductSpace ContDiff Topology ENNReal

open OMA.S_arxiv_2011_07244 BlaschkeLebesgue.ShapeVariation

open BlaschkeLebesgue.GroundStateConvexity BlaschkeLebesgue.GroundStateSelection

open BlaschkeLebesgue.Polarization BlaschkeLebesgue.SymmetricMinimizers

namespace BlaschkeLebesgue.CenteredGroundState

noncomputable def weight (x : Plane) : ℝ := Real.exp (-‖x‖^2)

private theorem weight_cont : Continuous weight := by unfold weight; fun_prop

private theorem weight_nonneg (x : Plane) : 0 ≤ weight x := (Real.exp_pos _).le

private theorem weight_bound (x : Plane) : ‖weight x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (weight_nonneg x)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))

noncomputable def moment (p : ℝ) (u : Plane → ℝ) : ℝ := ∫ x, weight x*‖u x‖^p

theorem moment_continuous {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p) :
    Continuous (fun U : Lp ℝ (ENNReal.ofReal p) (volume : Measure Plane) => moment p U) := by
  apply continuous_iff_seqContinuous.mpr
  intro v U h
  have hlim := GroundStateLimit.lp_limit (fun n => Lp.memLp (v n))
    (U := U) (by simpa only [Lp.toLp_coeFn] using h)
  exact weighted_power_approx hp zero_le_one zero_le_one weight weight_cont.measurable weight_nonneg
    (.of_forall fun x => by simpa only [Real.norm_of_nonneg (weight_nonneg x)] using weight_bound x)
    (fun _ (a : ℝ) => a) (.of_forall fun _ _ => by simp) (fun _ _ _ => rfl) _ _
    (fun n => Lp.memLp (v n)) (Lp.memLp U)
    (fun n => (Lp.memLp (v n)).1) (Lp.memLp U).1 hlim

theorem exists_centered_ground_state {K : Set Plane} (hK : IsCompact K) (hi : (interior K).Nonempty)
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    ∃ (U : Lp ℝ (ENNReal.ofReal p) (volume : Measure Plane))
      (G : Lp (Plane →L[ℝ] ℝ) (ENNReal.ofReal p) (volume : Measure Plane)),
      U ∈ limitSet K p (fun f => ∀ x, 0 ≤ f x) ∧ (∀ᵐ x, 0 ≤ U x) ∧
      ZeroTraceTrial K p U G ∧ energy p volume (U : Plane → ℝ) = 1 ∧
      energy p volume (G : Plane → Plane →L[ℝ] ℝ) = firstEigenvalue K p ∧
      ∀ V ∈ limitSet K p (fun f => ∀ x, 0 ≤ f x), moment p V ≤ moment p U := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hne (a : ℝ) (ha : firstEigenvalue K p < a) :
      (trialRange K p (fun f => ∀ x, 0 ≤ f x) a).Nonempty := by
    obtain ⟨f,hf,he⟩ := exists_nonnegative_minimizing_sequence hK hi hp
    obtain ⟨j,hj⟩ := (he.eventually_lt_const ha).exists
    have hc : HasCompactSupport (f j) := hK.of_isClosed_subset (isClosed_tsupport _)
      ((hf j).2.1.trans interior_subset)
    have hm : MemLp (f j) (ENNReal.ofReal p) volume := (hf j).1.continuous.memLp_of_hasCompactSupport hc
    exact ⟨_,f j,hm,(hf j).1,(hf j).2.1,(hf j).2.2.2,(hf j).2.2.1,hj.le,rfl⟩
  obtain ⟨U,hU,hmax⟩ := exists_maximal_value hK hp.le hne _ (moment_continuous hp.le)
  obtain ⟨f,hm,hf,he,hlim⟩ := trials_of_mem hK hp0 hU
  obtain ⟨G,hz,hu,hg⟩ := GroundStateLimit.attained_of_value_limit hK hp f
    (fun n => ⟨(hf n).1,(hf n).2.1,(hf n).2.2.2⟩) he hm U hlim
  exact ⟨U,G,hU,nonnegative_lp_limit hp0 hm (Lp.memLp U) (fun n => (hf n).2.2.1)
    (GroundStateLimit.lp_limit hm hlim),hz,hu,hg,hmax⟩

theorem ordered_of_moment {p s : ℝ} (hp : 0 < p) (hs : 0 < s) {n : Plane} (hn : ‖n‖ = 1)
    {u : Plane → ℝ} (hu : Measurable u) (hm : MemLp u (ENNReal.ofReal p) volume)
    (hnn : ∀ᵐ x, 0 ≤ u x)
    (hmax : moment p (sort (mirror n s) {x | ⟪n,x⟫<s} u) ≤ moment p u) :
    ∀ᵐ x ∂volume.restrict {x : Plane | ⟪n,x⟫<s}, u (mirror n s x) ≤ u x := by
  let e := mirror n s
  let F := {x : Plane | ⟪n,x⟫<s}
  let f (x : Plane) := ‖u x‖^p
  obtain ⟨hF,hd,hcover⟩ := mirror_halves hn s
  have hmpr := Caps.rigid_measurePreserving e
  have hnn' := hmpr.quasiMeasurePreserving.tendsto_ae.eventually hnn
  have hfi : Integrable f := energy_integrable hp hm
  have hfie : Integrable (fun x => f (e x)) :=
    (hmpr.integrable_comp_emb e.toHomeomorph.measurableEmbedding).mpr hfi
  have hfm : Measurable f := hu.norm.pow_const _
  have hsort : ∀ᵐ x, ‖sort e F u x‖^p = sort e F f x := by
    filter_upwards [hnn,hnn'] with x hx hy
    have h1 : 0 ≤ u (e x) := hy
    rcases le_total (u x) (u (e x)) with h | h
    · have h' : f x ≤ f (e x) := by
        simpa only [f,Real.norm_of_nonneg hx,Real.norm_of_nonneg h1] using Real.rpow_le_rpow hx h hp.le
      by_cases hF' : x ∈ F
      · simp only [sort,if_pos hF',max_eq_right h,max_eq_right h']; rfl
      · simp only [sort,if_neg hF',min_eq_left h,min_eq_left h']; rfl
    · have h' : f (e x) ≤ f x := by
        simpa only [f,Real.norm_of_nonneg hx,Real.norm_of_nonneg h1] using Real.rpow_le_rpow h1 h hp.le
      by_cases hF' : x ∈ F
      · simp only [sort,if_pos hF',max_eq_left h,max_eq_left h']; rfl
      · simp only [sort,if_neg hF',min_eq_right h,min_eq_right h']; rfl
  have hsi : Integrable (sort e F f) := (hfi.norm.add hfie.norm).mono'
    (measurable_sort e hF hfm).aestronglyMeasurable (by
      filter_upwards with x
      change ‖sort e F f x‖ ≤ ‖f x‖+‖f (e x)‖
      by_cases hx : x ∈ F <;> rcases le_total (f x) (f (e x)) with h | h <;>
        simp [sort,hx,h])
  have hw := weight_cont.measurable.aestronglyMeasurable (μ := (volume : Measure Plane))
  have hwb : ∀ᵐ x : Plane, ‖weight x‖ ≤ 1 := .of_forall weight_bound
  have hgain : Integrable (fun x => (weight x-weight (e x))*max (f (e x)-f x) 0) :=
    (hfie.sub hfi).pos_part.bdd_mul (hw.sub ((weight_cont.comp e.continuous).measurable.aestronglyMeasurable))
      (.of_forall fun x => (norm_sub_le _ _).trans (add_le_add (weight_bound x) (weight_bound (e x))))
  have hmax' : (∫ x, weight x*sort e F f x) ≤ ∫ x, weight x*f x := by
    calc
      _ = moment p (sort e F u) := integral_congr_ae (hsort.mono fun x hx => congrArg (weight x*·) hx.symm)
      _ ≤ _ := hmax
  have h := near_side_dominates e (mirror_involutive hn s) hF hd hcover weight f
    (by filter_upwards [ae_restrict_mem hF] with x hx; exact Real.exp_lt_exp.mpr (strict_radial_weight hn hs hx))
    (hfi.bdd_mul hw hwb) (hsi.bdd_mul hw hwb) hgain.integrableOn hmax'
  filter_upwards [h,ae_restrict_of_ae hnn,ae_restrict_of_ae hnn'] with x hx h0 h1
  have h1' : 0 ≤ u (e x) := h1
  change ‖u (e x)‖^p ≤ ‖u x‖^p at hx
  rw [Real.norm_of_nonneg h0,Real.norm_of_nonneg h1'] at hx
  exact (Real.rpow_le_rpow_iff h1' h0 hp).mp hx

end BlaschkeLebesgue.CenteredGroundState

end

section

open Set Filter Function Metric MeasureTheory Topology

open scoped RealInnerProductSpace ENNReal ContDiff

open OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.Caps BlaschkeLebesgue.GroundStateConvexity BlaschkeLebesgue.MinimizingTrials

open BlaschkeLebesgue.GroundStateSelection

namespace BlaschkeLebesgue.Polarization

theorem sort_memLp {e : Plane ≃ᵃⁱ[ℝ] Plane} {F : Set Plane} (hF : MeasurableSet F)
    {q : ℝ≥0∞} {f : Plane → ℝ} (hfm : Measurable f) (hf : MemLp f q volume) :
    MemLp (sort e F f) q volume := by
  have hcomp := hf.comp_measurePreserving (rigid_measurePreserving e)
  apply (hf.norm.add hcomp.norm).mono' (measurable_sort e hF hfm).aestronglyMeasurable
  filter_upwards with x
  change ‖sort e F f x‖ ≤ ‖f x‖+‖f (e x)‖
  by_cases hx : x∈F <;> rcases le_total (f x) (f (e x)) with h | h <;> simp [sort,hx,h]

noncomputable def sortLp (e : Plane ≃ᵃⁱ[ℝ] Plane) (F : Set Plane) (hF : MeasurableSet F)
    {q : ℝ≥0∞} (U : Lp ℝ q (volume : Measure Plane)) : Lp ℝ q (volume : Measure Plane) :=
  (sort_memLp (e := e) hF (Lp.stronglyMeasurable U).measurable (Lp.memLp U)).toLp _

private theorem sort_diff {e : Plane ≃ᵃⁱ[ℝ] Plane} {F : Set Plane} {f g : Plane → ℝ} (x : Plane) :
    |sort e F f x-sort e F g x| ≤ |f x-g x|+|f (e x)-g (e x)| := by
  have aux (a b c d : ℝ) :
      |max a b-max c d| ≤ |a-c|+|b-d| ∧ |min a b-min c d| ≤ |a-c|+|b-d| := by
    rcases le_total a b with h | h <;> rcases le_total c d with h' | h' <;>
      simp only [max_eq_left h,max_eq_right h,min_eq_left h,min_eq_right h,max_eq_left h',max_eq_right h',
        min_eq_left h',min_eq_right h'] <;> constructor <;>
      apply abs_le.mpr <;> constructor <;> linarith [le_abs_self (a-c),neg_le_abs (a-c),le_abs_self (b-d),
        neg_le_abs (b-d),abs_nonneg (a-c),abs_nonneg (b-d)]
  by_cases hx : x∈F
  · simpa only [sort,if_pos hx] using (aux (f x) (f (e x)) (g x) (g (e x))).1
  · simpa only [sort,if_neg hx] using (aux (f x) (f (e x)) (g x) (g (e x))).2

theorem lpNorm_sort_diff (e : Plane ≃ᵃⁱ[ℝ] Plane) (F : Set Plane) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {f g : Plane → ℝ} (hf : MemLp f q volume) (hg : MemLp g q volume) :
    lpNorm (sort e F f-sort e F g) q volume ≤ 2*lpNorm (f-g) q volume := by
  let d := f-g
  have dmem := hf.sub hg
  have dmem' := dmem.comp_measurePreserving (rigid_measurePreserving e)
  let B : Plane → ℝ := fun x => ‖d x‖+‖d (e x)‖
  have hB : MemLp B q volume := dmem.norm.add dmem'.norm
  have hbound := lpNorm_mono_real hB (f := sort e F f-sort e F g) (fun x => sort_diff x)
  have heq : lpNorm (d ∘ e) q volume = lpNorm d q volume := by
    rw [←toReal_eLpNorm dmem'.1,←toReal_eLpNorm dmem.1,eLpNorm_comp_measurePreserving dmem.1 (rigid_measurePreserving e)]
  have htri := lpNorm_add_le dmem.norm (g := fun x => ‖d (e x)‖) hq
  change lpNorm B q volume ≤ lpNorm (fun x => ‖d x‖) q volume+lpNorm (fun x => ‖(d ∘ e) x‖) q volume at htri
  rw [lpNorm_norm dmem.1,lpNorm_norm dmem'.1,heq] at htri
  exact hbound.trans (by dsimp [d] at htri; linarith)

theorem sort_energy (e : Plane ≃ᵃⁱ[ℝ] Plane) (hInv : Involutive e) {F : Set Plane}
    (hF : MeasurableSet F) (hd : Disjoint F (e '' F)) (hcover : ∀ᵐ x, x∈F ∪ e '' F)
    {p : ℝ} (hp : 0<p) {f : Plane → ℝ} (hfm : Measurable f) (hf : MemLp f (ENNReal.ofReal p) volume) :
    energy p volume (sort e F f)=energy p volume f :=
  sort_integral e hInv hF hd hcover f hfm (measurable_norm.pow_const p) (energy_integrable hp hf)

private theorem dist_trials {q : ℝ≥0∞} [Fact (1 ≤ q)] {f g : Plane → ℝ}
    (hf : MemLp f q volume) (hg : MemLp g q volume) :
    dist (hf.toLp f) (hg.toLp g) = lpNorm (f-g) q volume := by
  rw [dist_eq_norm,←MemLp.toLp_sub,Lp.norm_toLp,toReal_eLpNorm (hf.sub hg).1]

private theorem lp_power {q : ℝ} (hq : 0<q) {f : Plane → ℝ} (hf : MemLp f (ENNReal.ofReal q) volume) :
    ‖hf.toLp f‖^q = energy q volume f := by
  rw [Lp.norm_toLp,toReal_eLpNorm hf.1,lpNorm_power hq hf.1]

private theorem mem_of_asymptotic_trials {K : Set Plane} (hK : IsCompact K) {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 0<p) (w : ℕ → Plane → ℝ)
    (hw : ∀ n, ContDiff ℝ ∞ (w n) ∧ tsupport (w n) ⊆ interior K ∧ ∀ x, 0 ≤ w n x)
    (hm : ∀ n, MemLp (w n) (ENNReal.ofReal p) volume)
    (hMass : Tendsto (fun n => energy p volume (w n)) atTop (𝓝 1))
    (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 (firstEigenvalue K p)))
    (hE : ∀ n, energy p volume (fderiv ℝ (w n)) ≤ b n)
    {V : Lp ℝ (ENNReal.ofReal p) (volume : Measure Plane)}
    (hV : Tendsto (fun n => (hm n).toLp (w n)) atTop (𝓝 V)) :
    V ∈ limitSet K p (fun f => ∀ x, 0 ≤ f x) := by
  let m (n : ℕ) := energy p volume (w n)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hMass.eventually_const_lt zero_lt_one)
  let c (n : ℕ) := (m (n+N))^(-p⁻¹)
  let g (n : ℕ) := c n • w (n+N)
  have hc (n) : 0<c n := Real.rpow_pos_of_pos (hN _ (by omega)) _
  have hcPow (n) : (c n)^p = (m (n+N))⁻¹ := by
    have hn := hN (n+N) (by omega)
    rw [show (c n)^p = ((m (n+N))^(-p⁻¹))^p by rfl,←Real.rpow_mul hn.le]
    rw [show -p⁻¹*p = -1 by field_simp,Real.rpow_neg_one]
  have hscale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Plane → E) (n : ℕ) :
      energy p volume (c n • f)=c n^p*energy p volume f := by
    simp only [energy,Pi.smul_apply,norm_smul_of_nonneg (hc n).le,Real.mul_rpow (hc n).le (norm_nonneg _),integral_const_mul]
  have hm1 (n) : energy p volume (g n) = 1 := by
    rw [show g n = c n • w (n+N) by rfl,hscale,hcPow]
    exact inv_mul_cancel₀ (ne_of_gt (hN (n+N) (by omega)))
  have hgm (n) : MemLp (g n) (ENNReal.ofReal p) volume := (hm (n+N)).const_smul _
  have hsupport (n) : tsupport (g n) ⊆ interior K :=
    (tsupport_smul_subset_right (fun _ : Plane => c n) (w (n+N))).trans (hw _).2.1
  have hgs (n) := (hw (n+N)).1.const_smul (c n)
  have ht : Tendsto c atTop (𝓝 1) := by
    simpa only [c,m,comp_apply,Real.one_rpow] using (hMass.comp (tendsto_add_atTop_nat N)).rpow_const
      (p := -p⁻¹) (Or.inl one_ne_zero)
  refine mem_of_trials g hgm (fun n => ⟨hgs n,hsupport n,fun x => mul_nonneg (hc n).le ((hw _).2.2 x),hm1 n⟩) ?_ ?_
  · have hbound : Tendsto (fun n => c n^p*b (n+N)) atTop (𝓝 (firstEigenvalue K p)) := by
      simpa only [comp_apply,Real.one_rpow,one_mul] using (ht.rpow_const (p := p) (Or.inr hp.le)).mul (hb.comp (tendsto_add_atTop_nat N))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    · intro n
      simpa only [hm1 n,mul_one] using eigenvalue_mul_mass (f := g n) hK (hgs n) (hsupport n) hp
    · intro n
      change energy p volume (fderiv ℝ (c n • w (n+N))) ≤ _
      rw [fderiv_const_smul_field,hscale]
      exact mul_le_mul_of_nonneg_left (hE _) (Real.rpow_nonneg (hc n).le _)
  · have hh (n) : (hgm n).toLp (g n) = c n • (hm (n+N)).toLp (w (n+N)) := MemLp.toLp_const_smul _ _
    simp only [hh]
    simpa only [comp_apply,one_smul] using ht.smul (hV.comp (tendsto_add_atTop_nat N))

theorem sortLp_mem_limitSet {K : Set Plane} (hK : IsCompact K) (hconv : Convex ℝ K)
    {n : Plane} (hn : ‖n‖=1) {s : ℝ} (hs : 0<s) (hsym : MapsTo (mirror n 0) K K)
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1≤p)
    {U : Lp ℝ (ENNReal.ofReal p) (volume : Measure Plane)}
    (hU : U ∈ limitSet K p (fun f => ∀ x, 0 ≤ f x)) :
    sortLp (mirror n s) {x : Plane | ⟪n,x⟫<s} (mirror_halves hn s).1 U ∈
      limitSet K p (fun f => ∀ x, 0 ≤ f x) := by
  let q := ENNReal.ofReal p
  let e := mirror n s
  let F := {x : Plane | ⟪n,x⟫<s}
  obtain ⟨hF,hd,hcover⟩ := mirror_halves hn s
  have hp0 : 0<p := by linarith
  obtain ⟨f,hm,hf,hE,hA⟩ := trials_of_mem hK hp0 hU
  let ε (i : ℕ) : ℝ := 1/((i:ℝ)+1)
  have hε (i) : 0<ε i := by dsimp [ε]; positivity
  let w (i : ℕ) := smoothSort n s (ε i) (f i)
  let v (i : ℕ) := sort e F (f i)
  have hc (i) : HasCompactSupport (f i) :=
    hK.of_isClosed_subset (isClosed_tsupport _) ((hf i).2.1.trans interior_subset)
  have hcar (i) := smoothSort_carrier hn hs hconv hsym (hf i).2.2.1 (hc i) (hf i).2.1
  have hsw (i) : tsupport (w i) ⊆ interior K := by
    obtain ⟨_,_,hS,hw,_⟩ := hcar i
    exact (hw _ (hε i)).trans hS
  have hsv (i) : tsupport (v i) ⊆ K := by
    obtain ⟨_,_,hS,_,hv⟩ := hcar i
    exact hv.trans (hS.trans interior_subset)
  have hcw (i) : HasCompactSupport (w i) :=
    hK.of_isClosed_subset (isClosed_tsupport _) ((hsw i).trans interior_subset)
  have hws (i) : ContDiff ℝ ∞ (w i) := smooth_sort hn s (hε i) _ (hf i).1
  have hwm (i) : MemLp (w i) q volume := (hws i).continuous.memLp_of_hasCompactSupport (hcw i)
  have hvm (i) : MemLp (v i) q volume := sort_memLp hF (hf i).1.continuous.measurable (hm i)
  let u := sort e F U
  have hum : MemLp u q volume := sort_memLp hF (Lp.stronglyMeasurable U).measurable (Lp.memLp U)
  let V := hum.toLp u
  let I := K.indicator (fun _ => (1:ℝ))
  have hI : MemLp I q volume := memLp_indicator_const q hK.measurableSet 1 (Or.inr hK.measure_lt_top.ne)
  have hwv (i) : lpNorm (w i-v i) q volume ≤ (2*ε i)*lpNorm I q volume := by
    have hI' := hI.const_smul (2*ε i)
    have hbound : ∀ x, ‖(w i-v i) x‖ ≤ ((2*ε i) • I) x := by
      intro x
      by_cases hx : x∈K
      · simpa [I,hx,Real.norm_eq_abs] using smoothSort_error n s (hε i) (f i) x
      · have hw0 : w i x=0 := image_eq_zero_of_notMem_tsupport (fun h => hx (interior_subset (hsw i h)))
        have hv0 : v i x=0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hsv i h))
        simp [hw0,hv0,I,hx]
    refine (lpNorm_mono_real hI' hbound).trans_eq ?_
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (mul_nonneg (by norm_num) (hε i).le)]
  have hwLim : Tendsto (fun i => (hwm i).toLp (w i)) atTop (𝓝 V) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hbnd (i) : dist ((hwm i).toLp (w i)) V ≤
        (2*ε i)*lpNorm I q volume+2*lpNorm (f i-(U : Plane → ℝ)) q volume := by
      refine (dist_triangle _ ((hvm i).toLp (v i)) _).trans ?_
      rw [dist_trials (hwm i) (hvm i),show V=hum.toLp u by rfl,dist_trials (hvm i) hum]
      exact add_le_add (hwv i) (lpNorm_sort_diff e F Fact.out (hm i) (Lp.memLp U))
    have heps : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    exact squeeze_zero (fun _ => dist_nonneg) hbnd (by
      simpa using ((heps.const_mul 2).mul_const (lpNorm I q volume)).add
        ((BlaschkeLebesgue.GroundStateLimit.lp_limit hm hA).const_mul 2))
  have hun : ‖U‖^p=1 := by
    apply tendsto_nhds_unique (hA.norm.rpow_const (p := p) (Or.inr hp0.le))
    simp only [lp_power hp0,(hf _).2.2.2]
    exact tendsto_const_nhds
  have hvmass : ‖V‖^p=1 := by
    rw [show V=hum.toLp u by rfl,lp_power hp0 hum,sort_energy e (mirror_involutive hn s) hF hd hcover hp0
       (Lp.stronglyMeasurable U).measurable (Lp.memLp U),←lp_power hp0 (Lp.memLp U),Lp.toLp_coeFn,hun]
  have hmLim : Tendsto (fun i => energy p volume (w i)) atTop (𝓝 1) := by
    simpa only [lp_power hp0,hvmass] using hwLim.norm.rpow_const (p := p) (Or.inr hp0.le)
  exact mem_of_asymptotic_trials hK hp0 w (fun i => ⟨hws i,hsw i,smoothSort_nonneg s (hε i) (hf i).2.2.1⟩)
    hwm hmLim _ hE (fun i => smoothSort_energy hn s (hε i) (hf i).1 (hc i) (hcw i) hp) hwLim

end BlaschkeLebesgue.Polarization

end

section

open Set Filter Function Metric MeasureTheory Topology

open scoped RealInnerProductSpace ENNReal

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.Polarization

namespace BlaschkeLebesgue.DirectionalOrder

private lemma mirror_zero_near_le {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ⊤) {u : Plane → ℝ}
    (hu : MemLp u q volume) {n : Plane} (hn : ‖n‖ = 1)
    (hord : ∀ s : ℝ, 0 < s → ∀ᵐ x, ⟪n,x⟫ < s → u (mirror n s x) ≤ u x) :
    ∀ᵐ x, ⟪n,x⟫ < 0 → u (mirror n 0 x) ≤ u x := by
  let e (s : ℝ) : C(Plane,Plane) := ⟨mirror n s,(mirror n s).continuous⟩
  have hc : Continuous e := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : ℝ × Plane => mirror n z.1 z.2)
    simp only [mirror_apply hn]
    fun_prop
  let t (k : ℕ) := 1/((k:ℝ)+1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htpos k : 0 < t k := by dsimp [t]; positivity
  have hm (s : ℝ) : MeasurePreserving (e s) volume volume := BlaschkeLebesgue.Caps.rigid_measurePreserving _
  have hlim := (tendsto_const_nhds (x := hu.toLp u) (f := atTop (α := ℕ))).compMeasurePreservingLp
    ((hc.tendsto 0).comp ht) (fun k => hm (t k)) (hm 0) hq
  have hmeas := tendstoInMeasure_of_tendsto_Lp hlim
  have hpoint : TendstoInMeasure volume (fun k x => u (mirror n (t k) x)) atTop (fun x => u (mirror n 0 x)) :=
    hmeas.congr (fun k => (hu.comp_measurePreserving (hm (t k))).coeFn_toLp)
      (hu.comp_measurePreserving (hm 0)).coeFn_toLp
  obtain ⟨σ,_,hs⟩ := hpoint.exists_seq_tendsto_ae
  filter_upwards [hs,ae_all_iff.2 (fun k => hord (t k) (htpos k))] with x hx horder
  intro hx0
  exact le_of_tendsto hx (Eventually.of_forall fun k => horder (σ k) (hx0.trans (htpos _)))

theorem mirror_zero_symmetry {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ⊤) {u : Plane → ℝ}
    (hu : MemLp u q volume) {n : Plane} (hn : ‖n‖ = 1)
    (hord : ∀ d ∈ ({n,-n} : Set Plane), ∀ s : ℝ, 0 < s →
      ∀ᵐ x, ⟪d,x⟫ < s → u (mirror d s x) ≤ u x) :
    ∀ᵐ x, u (mirror n 0 x) = u x := by
  have hpos := mirror_zero_near_le hq hu hn (hord n (by simp))
  have hn' : ‖-n‖ = 1 := by simpa using hn
  have hneg := mirror_zero_near_le hq hu hn' (hord (-n) (by simp))
  have hmirror (x : Plane) : mirror (-n) 0 x = mirror n 0 x := by
    rw [mirror_apply hn',mirror_apply hn,inner_neg_left]
    module
  have hupp : ∀ᵐ x : Plane, u (mirror n 0 x) ≤ u x := by
    filter_upwards [hpos,hneg,mirror_gap_conull hn 0] with x hp hm hx
    rcases lt_or_gt_of_ne hx with h|h
    · exact hp h
    · rw [← hmirror]
      exact hm (by simpa only [inner_neg_left,neg_lt_zero] using h)
  filter_upwards [hupp,(BlaschkeLebesgue.Caps.rigid_measurePreserving (mirror n 0)).quasiMeasurePreserving.tendsto_ae.eventually hupp] with x hx hx'
  exact le_antisymm hx (by simpa only [mirror_involutive hn 0 x] using hx')

end BlaschkeLebesgue.DirectionalOrder

end

section

open Set Filter Function MeasureTheory

open scoped RealInnerProductSpace Topology ENNReal

open OMA.S_arxiv_2011_07244 BlaschkeLebesgue.ShapeVariation

open BlaschkeLebesgue.GroundStateConvexity BlaschkeLebesgue.GroundStateSelection

open BlaschkeLebesgue.Polarization BlaschkeLebesgue.CenteredGroundState

namespace BlaschkeLebesgue.DirectionalOrder

theorem exists_ordered_ground_state {K : Set Plane} (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) {p : ℝ} (hp : 1 < p) :
    ∃ (u : Plane → ℝ) (G : Plane → Plane →L[ℝ] ℝ), Measurable u ∧ Measurable G ∧
      (∀ᵐ x, 0 ≤ u x) ∧ ZeroTraceTrial K p u G ∧ energy p volume u = 1 ∧
      energy p volume G = firstEigenvalue K p ∧
      ∀ n : Plane, ‖n‖ = 1 → MapsTo (mirror n 0) K K →
        (∀ s > (0:ℝ), ∀ᵐ x, ⟪n,x⟫<s → u (mirror n s x) ≤ u x) ∧
        (∀ᵐ x, 0 < ⟪n,x⟫ → G x n ≤ 0) ∧ (∀ᵐ x, u (mirror n 0 x) = u x) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  obtain ⟨U,G,hU,h0,hz,hm,he,hmax⟩ := exists_centered_ground_state hK hi hp
  have hu := (Lp.stronglyMeasurable U).measurable
  have hord (n : Plane) (hn : ‖n‖=1) (hK' : MapsTo (mirror n 0) K K) (s : ℝ) (hs : 0<s) :
      ∀ᵐ x, ⟪n,x⟫<s → U (mirror n s x) ≤ U x := by
    let F := {x : Plane | ⟪n,x⟫<s}
    let e := mirror n s
    have hF := (mirror_halves hn s).1
    have hsrt := sortLp_mem_limitSet hK hc hn hs hK' hp.le hU
    have ha : (sortLp e F hF U : Plane → ℝ) =ᵐ[volume] sort e F U :=
      (sort_memLp (e := e) hF hu (Lp.memLp U)).coeFn_toLp
    have heq : moment p (sortLp e F hF U) = moment p (sort e F U) :=
      integral_congr_ae (ha.mono fun x h => congrArg (fun t : ℝ => weight x*‖t‖^p) h)
    exact (ae_restrict_iff' hF).mp (ordered_of_moment (zero_lt_one.trans hp) hs hn hu (Lp.memLp U) h0
      (heq ▸ hmax _ hsrt))
  refine ⟨U,G,hu,(Lp.stronglyMeasurable G).measurable,h0,hz,hm,he,fun n hn hsym =>
    ⟨hord n hn hsym,outward_weak_derivative_nonpos hp.le hK hz hu hn (hord n hn hsym),?_⟩⟩
  apply mirror_zero_symmetry (by simp : ENNReal.ofReal p ≠ ⊤) (Lp.memLp U) hn
  intro d hd
  rcases Set.mem_insert_iff.mp hd with h | h
  · exact h ▸ hord n hn hsym
  · have hd' := Set.mem_singleton_iff.mp h
    subst d
    have hn' : ‖-n‖=1 := by simpa using hn
    have hm' (x : Plane) : mirror (-n) 0 x = mirror n 0 x := by
      rw [mirror_apply hn',mirror_apply hn,inner_neg_left]; module
    exact hord (-n) hn' fun x hx => by rw [hm']; exact hsym hx

end BlaschkeLebesgue.DirectionalOrder

end

section

open Set Filter MeasureTheory Function

open scoped Topology ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.GroundStateConvexity BlaschkeLebesgue.Polarization

namespace BlaschkeLebesgue.ShapeVariation

theorem ground_essentially_bounded {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1 < p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (hu : Measurable u) (hg : Measurable G) (hn : ∀ᵐ x, 0 ≤ u x)
    (hm : energy p volume u = 1) (he : energy p volume G = firstEigenvalue K p) :
    ∃ M : ℝ, 0 < M ∧ ∀ᵐ x, u x ≤ M := by
  have hp0 := zero_lt_one.trans hp
  have hlam : 0 ≤ firstEigenvalue K p := he ▸ integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg _) _)
  have hmass : (∫ x, |u x|^p) = 1 := by simpa only [energy,Real.norm_eq_abs] using hm
  have hsat : (∫ x, ‖G x‖^p) = firstEigenvalue K p*(∫ x, |u x|^p) := by simpa only [energy,hmass,mul_one] using he
  obtain ⟨B,hB,hgain⟩ := truncation_gain hK hp hz hu hg hn hlam hsat
  have hi := energy_integrable hp0 hz.1
  have hnE (t : ℝ) : 0 ≤ tailMass p t u := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hmono : Antitone (fun t => tailMass p t u) := by
    intro k l h
    apply setIntegral_mono_set hi.integrableOn (.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      (.of_forall fun x hx => h.trans_lt hx)
  have hinit : tailMass p 0 u ≤ 1 :=
    (setIntegral_le_integral hi (.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)).trans_eq hm
  obtain ⟨M,hM,ht⟩ := LevelIteration.extinction hp0 hB _ hnE hmono hinit (fun k l hk hl =>
    mass_level_step hp0 hk hl hz.1 hu (hgain k hk).1 (hgain k hk).2)
  refine ⟨M,hM,?_⟩
  have hT : MeasurableSet {x | M < u x} := measurableSet_lt measurable_const hu
  have he0 := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (f := ae (volume.restrict {x | M<u x})) fun x => Real.rpow_nonneg (norm_nonneg (u x)) p)
    hi.integrableOn).mp ht
  filter_upwards [(ae_restrict_iff' hT).mp he0] with x hx
  by_contra! hh
  exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hM.trans hh).ne') p).ne' (hx hh)

theorem exists_bounded_ordered_ground_state {K : Set Plane} (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) {p : ℝ} (hp : 1 < p) :
    ∃ (u : Plane → ℝ) (G : Plane → Plane →L[ℝ] ℝ) (M : ℝ), Measurable u ∧ Measurable G ∧
      (∀ᵐ x, 0 ≤ u x ∧ u x ≤ M) ∧ ZeroTraceTrial K p u G ∧ energy p volume u = 1 ∧
      energy p volume G = firstEigenvalue K p ∧
      ∀ n : Plane, ‖n‖ = 1 → MapsTo (mirror n 0) K K →
        (∀ s > (0:ℝ), ∀ᵐ x, ⟪n,x⟫<s → u (mirror n s x) ≤ u x) ∧
        (∀ᵐ x, 0 < ⟪n,x⟫ → G x n ≤ 0) ∧ (∀ᵐ x, u (mirror n 0 x) = u x) := by
  obtain ⟨u,G,hu,hg,hn,hz,hm,he,hord⟩ := DirectionalOrder.exists_ordered_ground_state hK hc hi hp
  obtain ⟨M,_,hM⟩ := ground_essentially_bounded hK hp hz hu hg hn hm he
  exact ⟨u,G,M,hu,hg,hn.and hM,hz,hm,he,hord⟩

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Filter Function MeasureTheory Topology Metric

open scoped RealInnerProductSpace NNReal ENNReal ContDiff

open OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.ComparisonCells BlaschkeLebesgue.LogEstimate

open BlaschkeLebesgue.Polarization BlaschkeLebesgue.Caps BlaschkeLebesgue.CircleReflection

open BlaschkeLebesgue.CircularHexagons BlaschkeLebesgue.CircularSectors

open BlaschkeLebesgue.HexagonComparison BlaschkeLebesgue.PiconeRange

open BlaschkeLebesgue.GroundStateConvexity

namespace BlaschkeLebesgue.MixedBoundaryTests.Cell

variable {K : Set Plane} (D : Cell K)

private theorem native_integrable {p : ℝ} (hp : 1<p) {P : ℝ×ℝ→ℝ} (hP : ContDiff ℝ ∞ P)
    (hcP : HasCompactSupport P) (h0 : P 0=0) {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ}
    (hu : Measurable u) (hg : Measurable G) (hz : ZeroTraceTrial K p u G) :
    Integrable (fun x => flux p (G x) (D.rawGradient P u G x)) ∧
    Integrable (fun x => mass p (u x) (D.rawValue P u x)) := by
  obtain ⟨hv,hH⟩ := D.raw_meas hP hu hg
  obtain ⟨hvm,hHm⟩ := D.raw_mem hp.le hP hcP h0 hz.1 hz.2.1
  exact ⟨integrable_flux hp hz.2.1 hHm hg hH,integrable_mass hp hz.1 hvm hu hv⟩

private theorem swapped_integrable {p : ℝ} (hp : 1<p) {P : ℝ×ℝ→ℝ} (hP : ContDiff ℝ ∞ P)
    (hcP : HasCompactSupport P) (h0 : P 0=0) {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ}
    (hu : Measurable u) (hg : Measurable G) (hz : ZeroTraceTrial K p u G) :
    Integrable (fun x => flux p (reflectedG D.E G x) (D.swappedGradient P u G x)) ∧
    Integrable (fun x => mass p (u (D.E x)) (P (u (D.E x),u x))) := by
  obtain ⟨hf,hm⟩ := D.native_integrable hp hP hcP h0 hu hg hz
  have he := rigid_measurePreserving D.E
  have hQ (x : Plane) : flux p (reflectedG D.E G x) (D.swappedGradient P u G x) =
      flux p (G (D.E x)) (D.rawGradient P u G (D.E x)) := by
    rw [←D.pull_gradient]; exact rigid_flux _ _ _ _
  simp_rw [hQ]
  refine ⟨he.integrable_comp_of_integrable hf,?_⟩
  simpa only [comp_def,rawValue,show ∀ x, D.E (D.E x)=x from bisect_involutive _ _]
    using he.integrable_comp_of_integrable hm

theorem picone_proportional {p M : ℝ} (hp : 1<p) (hK : IsCompact K) (hc : Convex ℝ K)
    {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ} (hz : ZeroTraceTrial K p u G)
    (hu : Measurable u) (hg : Measurable G) (hbound : ∀ᵐ x, u x∈Icc 0 M)
    (hm : 0<∫ x, |u x|^p) (he : (∫ x, ‖G x‖^p)=firstEigenvalue K p*(∫ x, |u x|^p))
    (hSign : ∀ᵐ x ∂volume.restrict (D.region 0), flux p (G x) (coeff D.independent 0) ≤ 0)
    {n : Plane} (hn : ‖n‖=1) (hnK : MapsTo (mirror n 0) K K)
    (hside : ∀ x, 0≤⟪n,x⟫ ↔ 0≤D.X 1 x) (hside' : ∀ x, 0<⟪n,x⟫ ↔ 0<D.X 1 x)
    (husym : ∀ᵐ x, u (mirror n 0 x)=u x) :
    ∀ᵐ x, x∈D.region 0 → u x<u (D.E x) → u x • reflectedG D.E G x=u (D.E x) • G x := by
  let v := u ∘ D.E
  let H := reflectedG D.E G
  let A := D.region 0 ∩ {x | u x<v x}
  let ν := volume.restrict A
  let R := (InnerProductSpace.toDual ℝ Plane).symm
  let g (x : Plane) := R (G x)
  let h (x : Plane) := R (H x)
  let eig := firstEigenvalue K p
  have hA : MeasurableSet A := (D.open_region 0).measurableSet.inter (measurableSet_lt hu (hu.comp D.E.continuous.measurable))
  have hfinite : volume A ≠ ⊤ := ((measure_mono (show A⊆closedBall D.c 1 from
    fun _ hx => ball_subset_closedBall hx.1.2)).trans_lt (isCompact_closedBall D.c 1).measure_lt_top).ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hfinite
  have hR := (rigid_measurePreserving D.E).quasiMeasurePreserving.tendsto_ae
  have hvb : ∀ᵐ x, v x∈Icc 0 M := hR.eventually hbound
  have hpos := GroundStatePositivity.positive_ae_interior hp hK hc hz hu hg (hbound.mono fun _ hx => hx.1) hm he
  have hV : ∀ᵐ x ∂ν, 0<u x ∧ 0<v x ∧ u x≤M ∧ v x≤M := by
    apply (ae_restrict_iff' hA).mpr
    filter_upwards [hbound,hvb,hpos,hR.eventually hpos] with x h1 h2 h3 h4 hA'
    exact ⟨h3 (D.region_interior 0 hA'.1),h4 (D.region_interior 1 ((D.reflected_region 0 x).2 hA'.1)),h1.2,h2.2⟩
  let F (ε : ℝ) (x : Plane) := weakFluxDiff p ((u x+ε)/(v x+ε)) ((v x+ε)/(u x+ε)) (g x) (h x)
  have hreg (ε : ℝ) (hε : 0<ε) : Integrable (F ε) ν ∧
      (∫ x, F ε x ∂ν) ≤ eig * ∫ x, massDefect p ε (u x) (v x) ∂ν := by
    let U := upper p ε M
    let L := lower p ε M
    have hU := upper_smooth p M hε
    have hL := lower_smooth p M hε
    let fU (x : Plane) := flux p (G x) (D.rawGradient U u G x)
    let fL (x : Plane) := flux p (H x) (D.swappedGradient L u G x)
    let mU (x : Plane) := mass p (u x) (D.rawValue U u x)
    let mL (x : Plane) := mass p (v x) (L (v x,u x))
    have hUset : (D.region 0 ∩ {x | 0<D.rawValue U u x} : Set Plane) =ᵐ[volume] A := by
      filter_upwards [hbound,hvb] with x h1 h2
      exact propext (and_congr_right fun _ => upper_pos_iff (zero_lt_one.trans hp) hε h1 h2)
    have hLset : (D.region 0 ∩ {x | 0<L (v x,u x)} : Set Plane) =ᵐ[volume] A := by
      filter_upwards [hbound,hvb] with x h1 h2
      exact propext (and_congr_right fun _ => lower_pos_iff (zero_lt_one.trans hp) hε h2 h1)
    have hW := D.signed_positive hK hp hz hu hg he hSign hU (upper_compact p ε M) (upper_diag p M hε)
    have hX := D.even_positive_reflected hK hp hz hu hg he hn hnK hside hside' husym hL (lower_compact p ε M) (lower_diag p M hε)
    dsimp only at hW hX
    rw [Measure.restrict_congr_set hUset] at hW
    rw [Measure.restrict_congr_set hLset] at hX
    change eig*(∫ x, mU x ∂ν)≤∫ x, fU x ∂ν at hW
    change (∫ x, fL x ∂ν)=eig*∫ x, mL x ∂ν at hX
    obtain ⟨hfU,hmU⟩ := D.native_integrable hp hU (upper_compact p ε M) (upper_diag p M hε 0) hu hg hz
    obtain ⟨hfL,hmL⟩ := D.swapped_integrable hp hL (lower_compact p ε M) (lower_diag p M hε 0) hu hg hz
    have hfo : (fun x => fL x-fU x) =ᵐ[ν] F ε := by
      filter_upwards [hV] with x hx
      exact flux_bridge hε ⟨hx.1.le,hx.2.2.1⟩ ⟨hx.2.1.le,hx.2.2.2⟩ (G x) (H x)
    have hmo : (fun x => mL x-mU x) =ᵐ[ν] fun x => massDefect p ε (u x) (v x) := by
      filter_upwards [hV] with x hx
      exact mass_bridge hε hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
    refine ⟨(hfL.integrableOn.sub hfU.integrableOn).congr hfo,?_⟩
    rw [←integral_congr_ae hfo,←integral_congr_ae hmo,integral_sub (show Integrable fL ν from hfL.integrableOn) (show Integrable fU ν from hfU.integrableOn),
      integral_sub (show Integrable mL ν from hmL.integrableOn) (show Integrable mU ν from hmU.integrableOn),mul_sub]
    exact sub_le_sub hX.le hW
  have hP := ae_proportional_of_mixed_tests ν g h hp (u := u) (v := v) hu.aemeasurable
    (hu.comp D.E.continuous.measurable).aemeasurable hV (eig := eig)
    (fun ε hε => by simpa only [F,weakFluxDiff_eq_remainders hp] using (hreg ε hε).1)
    (fun ε hε => by simpa only [F,weakFluxDiff_eq_remainders hp] using (hreg ε hε).2)
  have hfinal : ∀ᵐ x ∂ν, u x • H x=v x • G x := by
    filter_upwards [hV,hP] with x hx h'
    apply R.injective
    rw [map_smul,map_smul]
    change u x • h x=v x • g x
    rw [h',smul_smul,mul_div_cancel₀ _ hx.1.ne']
  filter_upwards [(ae_restrict_iff' hA).mp hfinal] with x hx hF hlt using hx ⟨hF,hlt⟩

theorem exists_ordered_hexagon_state {r p : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r≤1/2)
    {a : Fin 3→Plane} (ha : IsEquilateralFrame a) (hp : 1<p) :
    let K := circularHexagon r a
    ∃ (u : Plane→ℝ) (G : Plane→Plane→L[ℝ]ℝ) (M : ℝ), Measurable u ∧ Measurable G ∧
      (∀ᵐ x, u x∈Icc 0 M) ∧ ZeroTraceTrial K p u G ∧ energy p volume u=1 ∧
      energy p volume G=firstEigenvalue K p ∧
      ∀ i : Side, let D := actualCell hlo hhi ha i
        ∀ᵐ x, x∈D.region 0 → u (D.E x)≤u x := by
  let K := circularHexagon r a
  have hB := RadialDeformation.hexagon_gaugeBody hlo hhi ha
  have hK : IsCompact K := (isCompact_closedBall (0 : Plane) 1).of_isClosed_subset hB.closed hB.outer
  have hI : (interior K).Nonempty := ⟨0,mem_interior_iff_mem_nhds.mpr hB.zero_nhds⟩
  obtain ⟨u,G,M,hu,hg,hb,hz,hm,he,hord⟩ := exists_bounded_ordered_ground_state hK hB.convex hI hp
  refine ⟨u,G,M,hu,hg,hb,hz,hm,he,?_⟩
  have hm1 : (∫ x, |u x|^p)=1 := by simpa only [energy,Real.norm_eq_abs] using hm
  have hm' : 0<∫ x, |u x|^p := hm1 ▸ zero_lt_one
  have he' : (∫ x, ‖G x‖^p)=firstEigenvalue K p*(∫ x, |u x|^p) := by simpa only [energy,hm1,mul_one] using he
  intro i
  let D := actualCell hlo hhi ha i
  obtain ⟨n,_,hn,_,hnK,_,hs,hs',_⟩ := actual_cell_normals hlo hhi ha i
  have hSign := actual_normal_sign hlo hhi ha i p (G := G) fun m hm hmk => (hord m hm hmk).2.1
  exact D.ground_state_order_of_picone hp hK hB.convex hz hu hg (hb.mono fun _ h => h.1) hm' he'
    (D.picone_proportional hp hK hB.convex hz hu hg hb hm' he' hSign hn hnK hs hs' (hord n hn hnK).2.2)

end BlaschkeLebesgue.MixedBoundaryTests.Cell

end

section

open Set Filter Function MeasureTheory Topology Metric

open scoped RealInnerProductSpace NNReal ENNReal

open OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.ComparisonCells

open BlaschkeLebesgue.Polarization BlaschkeLebesgue.Caps BlaschkeLebesgue.CircleReflection

open BlaschkeLebesgue.CircularHexagons BlaschkeLebesgue.CircularSectors

open BlaschkeLebesgue.LocalDiskWork BlaschkeLebesgue.ReflectedBoundaryStress

namespace BlaschkeLebesgue.MixedBoundaryTests.Cell

variable {K : Set Plane} (D : Cell K)

theorem closer_inner (x : Plane) : dist x D.b<dist x D.a ↔ D.X 0 x<D.X 1 x := by
  let A := D.a-D.q
  let B := D.b-D.q
  let y := x-D.q
  have hN : ‖A‖=‖B‖ := by
    have hh := D.E.dist_map D.a D.q
    rw [D.fixed_q,bisect_left] at hh
    simpa only [A,B,dist_eq_norm] using hh.symm
  have hNe : 0<‖A-B‖^2 := by
    apply sq_pos_of_pos
    apply norm_pos_iff.mpr
    intro hz
    have H := (coord_vector D.independent)
    change coeff D.independent 0 A=1 ∧ coeff D.independent 0 B=0 ∧ _ at H
    exact one_ne_zero (H.1.symm.trans ((congrArg (coeff D.independent 0) (sub_eq_zero.mp hz)).trans H.2.1))
  have he : y=D.X 0 x • A+D.X 1 x • B := coord_expansion D.independent x
  have hsq : dist x D.a^2-dist x D.b^2 = (D.X 1 x-D.X 0 x)*‖A-B‖^2 := by
    rw [dist_eq_norm,dist_eq_norm,show x-D.a=y-A by dsimp [y,A]; abel,
      show x-D.b=y-B by dsimp [y,B]; abel,norm_sub_sq_real y A,norm_sub_sq_real y B,norm_sub_sq_real A B]
    simp only [he,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,real_inner_comm B A,hN]
    ring
  calc dist x D.b<dist x D.a ↔ dist x D.b^2<dist x D.a^2 := (sq_lt_sq₀ dist_nonneg dist_nonneg).symm
       _ ↔ 0<(D.X 1 x-D.X 0 x)*‖A-B‖^2 := by rw [←hsq,sub_pos]
       _ ↔ _ := by rw [mul_pos_iff_of_pos_right hNe,sub_pos]

private theorem wedge_coordinate {r : ℝ} (hlo : 1-1/Real.sqrt 3≤r) (hhi : r≤1/2)
    {u : Fin 3→Plane} (hu : IsEquilateralFrame u) (s : Side) :
    let D := actualCell hlo hhi hu s
    ∀ x∈sideWedge r u s, 0≤D.X 1 x := by
  let D := actualCell hlo hhi hu s
  let ξ := (1-2*r)/(2-3*r)
  let e := u s.val.1
  let L := coeff D.independent 1
  have hξ : ξ < 1-r := by
    dsimp [ξ]; rw [div_lt_iff₀ (show 0<2-3*r by linarith)]; nlinarith [sq_nonneg (r-1/2)]
  have hA : D.a-D.q=(1-r-ξ) • e := (sub_smul ..).symm
  have hL : L (D.a-D.q)=0 := (coord_vector D.independent).2.2.1
  rw [hA,map_smul,smul_eq_mul] at hL
  have hLe := (mul_eq_zero.mp hL).resolve_left (sub_pos.mpr hξ).ne'
  have hq : L D.q=0 := by change L (ξ • e)=0; simp [hLe]
  have ha : L D.a=0 := by
    have H := (coord_vector D.independent).2.2.1
    change L (D.a-D.q)=0 at H
    simpa [hq] using H
  have hb : L D.b=1 := by
    have H := (coord_vector D.independent).2.2.2
    change L (D.b-D.q)=1 at H
    simpa [hq] using H
  change ∀ x∈sideWedge r u s, 0≤D.X 1 x
  rintro x ⟨l,t,_,ht,hx⟩
  change x=l • D.a+t • D.b at hx
  change 0≤L (x-D.q)
  simpa only [hx,map_sub,map_add,map_smul,ha,hb,hq,smul_eq_mul,mul_zero,mul_one,zero_add,sub_zero] using ht

theorem order_on_patch {r p : ℝ} (hlo : 1-1/Real.sqrt 3≤r) (hhi : r≤1/2)
    {a : Fin 3→Plane} (ha : IsEquilateralFrame a) (i : Side) (hp : 0<p)
    {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ} (hz : ZeroTraceTrial (circularHexagon r a) p u G)
    (horder : let D := actualCell hlo hhi ha i
      ∀ᵐ x, x∈D.region 0 → u (D.E x)≤u x) :
    let D := actualCell hlo hhi ha i
    ∀ᵐ x, x∈patch r a i → dist x D.b≤dist x D.a → u (D.E x)≤u x := by
  let D := actualCell hlo hhi ha i
  have hB := RadialDeformation.hexagon_gaugeBody hlo hhi ha
  have hK := (isCompact_closedBall (0 : Plane) 1).of_isClosed_subset hB.closed hB.outer
  obtain ⟨n,_,hn,_,_,_,hs,hs',_⟩ := actual_cell_normals hlo hhi ha i
  have hN : ∀ᵐ x, D.X 1 x≠0 := by
    filter_upwards [mirror_gap_conull hn 0] with x hx h0
    apply hx
    exact le_antisymm (le_of_not_gt fun h => ((hs' x).mp h).ne' h0) ((hs x).mpr h0.ge)
  have hR := (rigid_measurePreserving D.E).quasiMeasurePreserving.tendsto_ae
  filter_upwards [horder,hR.eventually hN,D.fields_outside hp hK hz] with x hu hne hout hpatch hdist
  rcases hdist.eq_or_lt with h|h
  · rw [show D.E x=x from bisect_fixed h.symm]
  by_cases hB : x∈ball D.c 1
  · have hX := lt_of_le_of_ne (wedge_coordinate hlo hhi ha i (D.E x) (interior_subset hpatch.2)) hne.symm
    have h0 : D.X 1 (D.E x)=D.X 0 x := (coeff_reflection D.independent D.fixed_q x).2
    exact hu ⟨⟨h0 ▸ hX,(D.closer_inner x).1 h⟩,hB⟩
  · exact le_of_eq ((hout hB).2.2.1.trans (hout hB).1.symm)

end BlaschkeLebesgue.MixedBoundaryTests.Cell

end

section

open Set Filter Function MeasureTheory Metric

open scoped Topology ENNReal ContDiff Manifold

open OMA.S_arxiv_2011_07244

namespace BlaschkeLebesgue.ShapeVariation

theorem smooth_cutoff {S O : Set Plane} (hc : IsCompact S) (ho : IsOpen O) (hi : S⊆O) :
    ∃ χ : Plane → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
      (∀ x ∈ S, χ =ᶠ[𝓝 x] (fun _ => 1)) ∧ ∀ x, χ x ∈ Icc 0 1 := by
  obtain ⟨δ,hδ,hsub⟩ := hc.exists_cthickening_subset_open ho hi
  let B := cthickening δ S
  have hB : IsCompact B := hc.cthickening
  have hSB : S⊆interior B := (self_subset_thickening hδ S).trans (thickening_subset_interior_cthickening _ _)
  obtain ⟨χ,h1,h0,hχ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓘(ℝ,Plane)) (n := ⊤) hc.isClosed hSB
  have ht : tsupport χ ⊆ B := closure_minimal (fun x hx => by
    by_contra hb; exact hx (h0 x hb)) hB.isClosed
  exact ⟨χ,χ.contMDiff.contDiff,hB.of_isClosed_subset (isClosed_tsupport _) ht,ht.trans hsub,
    fun _ hx => h1.filter_mono (nhds_le_nhdsSet hx),hχ⟩

theorem ZeroTraceTrial.ae_congr {K : Set Plane} {p : ℝ} {u v : Plane → ℝ}
    {G H : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (hv : u =ᵐ[volume] v) (hH : G =ᵐ[volume] H) : ZeroTraceTrial K p v H := by
  obtain ⟨hu,hG,f,hf,hfu,hfG⟩ := hz
  have aux {E : Type} [NormedAddCommGroup E] {a b c : Plane → E} (he : a =ᵐ[volume] b) :
      lpNorm (c-a) (ENNReal.ofReal p) volume = lpNorm (c-b) (ENNReal.ofReal p) volume := by
    have hh := (EventuallyEq.rfl (f := c)).sub he
    by_cases hm : AEStronglyMeasurable (c-a) volume
    · rw [←toReal_eLpNorm hm,←toReal_eLpNorm (hm.congr hh),eLpNorm_congr_ae hh]
    · rw [lpNorm_of_not_aestronglyMeasurable hm,lpNorm_of_not_aestronglyMeasurable (fun h => hm (h.congr hh.symm))]
  exact ⟨hu.ae_eq hv,hG.ae_eq hH,f,hf,hfu.congr (fun _ => aux hv),hfG.congr (fun _ => aux hH)⟩

theorem ZeroTraceTrial.localize {K L S : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1≤p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (hc : IsCompact S) (hi : S⊆interior L) (hs : ∀ᵐ x, x∉S → u x=0 ∧ G x=0) :
    ZeroTraceTrial L p u G := by
  obtain ⟨χ,hd,hcomp,ht,h1,_⟩ := smooth_cutoff hc isOpen_interior hi
  have h := hz.mul_smooth_into hK hp hd hcomp (inter_subset_left.trans ht)
  apply h.ae_congr
  · filter_upwards [hs] with x hx
    by_cases h : x∈S
    · simp [(h1 x h).self_of_nhds]
    · simp [(hx h).1]
  · filter_upwards [hs] with x hx
    by_cases h : x∈S
    · simp [(h1 x h).self_of_nhds,(h1 x h).fderiv_eq]
    · simp [(hx h).1,(hx h).2]

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Filter Function MeasureTheory Metric

open scoped Topology ENNReal NNReal ContDiff

open OMA.S_arxiv_2011_07244 BlaschkeLebesgue.MixedBoundaryTests

namespace BlaschkeLebesgue.ShapeVariation

theorem map_inverse_le {T : Plane ≃ₜ Plane} (hT : Differentiable ℝ T) {C : ℝ}
    (hb : ∀ x, |(fderiv ℝ T x).det|≤C) :
    Measure.map T.symm volume ≤ (ENNReal.ofReal C) • volume := by
  rw [Measure.le_iff]
  intro s hs
  rw [Measure.map_apply T.symm.continuous.measurable hs,←T.image_eq_preimage_symm,
    ←lintegral_abs_det_fderiv_eq_addHaar_image volume hs
      (fun x _ => (hT x).hasFDerivAt.hasFDerivWithinAt) T.injective.injOn]
  calc
    _ ≤ ∫⁻ _ in s, ENNReal.ofReal C := lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hb x)
    _ = _ := by simp

theorem transport_lp_bound {E : Type} [NormedAddCommGroup E] {p C : ℝ}
    (hp : 0<p) {T : Plane → Plane} (hT : Measurable T)
    (hmap : Measure.map T volume ≤ (ENNReal.ofReal C) • volume)
    {f : Plane → E} (hf : MemLp f (ENNReal.ofReal p) volume) :
    MemLp (f ∘ T) (ENNReal.ofReal p) volume ∧
    lpNorm (f ∘ T) (ENNReal.ofReal p) volume ≤ (ENNReal.ofReal C ^ (p⁻¹)).toReal * lpNorm f (ENNReal.ofReal p) volume := by
  let c := ENNReal.ofReal C
  let q := ENNReal.ofReal p
  have hm : MemLp f q (Measure.map T volume) := MemLp.mono_measure hmap (hf.smul_measure ENNReal.ofReal_ne_top)
  have hc := hm.comp_of_map hT.aemeasurable
  refine ⟨hc,?_⟩
  have he := eLpNorm_mono_measure (p := q) f hmap
  rw [eLpNorm_map_measure hm.1 hT.aemeasurable,eLpNorm_smul_measure_of_ne_top (by simp [q]),
    one_div, ENNReal.toReal_inv, show q.toReal=p by exact ENNReal.toReal_ofReal hp.le] at he
  have hfin : (c ^ p⁻¹) * eLpNorm f q volume ≠ (⊤ : ℝ≥0∞) := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hp.le) ENNReal.ofReal_ne_top) hf.eLpNorm_ne_top
  simpa only [ENNReal.toReal_mul,toReal_eLpNorm hc.1,toReal_eLpNorm hf.1] using ENNReal.toReal_mono hfin he

theorem strong_transport {E : Type} [NormedAddCommGroup E] {p C : ℝ} (hp : 0<p)
    {T : Plane → Plane} (hT : Measurable T) (hmap : Measure.map T volume ≤ (ENNReal.ofReal C) • volume)
    {f : ℕ → Plane → E} {v : Plane → E} (hf : Strong p f v) :
    Strong p (fun i => f i ∘ T) (v ∘ T) := by
  refine ⟨fun i => (transport_lp_bound hp hT hmap (hf.seq_mem i)).1,
    (transport_lp_bound hp hT hmap hf.mem).1,?_⟩
  apply squeeze_zero (fun _ => lpNorm_nonneg) (fun i => (transport_lp_bound hp hT hmap ((hf.seq_mem i).sub hf.mem)).2)
  simpa using hf.lim.const_mul ((ENNReal.ofReal C ^ p⁻¹).toReal)

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Filter Function MeasureTheory Metric

open scoped Topology ENNReal NNReal ContDiff

open OMA.S_arxiv_2011_07244 BlaschkeLebesgue.MixedBoundaryTests

namespace BlaschkeLebesgue.ShapeVariation

noncomputable def transportedField (e : Plane ≃ₜ Plane) (G : Plane → Plane →L[ℝ] ℝ)
    (y : Plane) : Plane →L[ℝ] ℝ := (G (e.symm y)).comp (fderiv ℝ e.symm y)

theorem ZeroTraceTrial.transport {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1≤p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (e : Plane ≃ₜ Plane) (he : Differentiable ℝ e) (hinv : ContDiff ℝ 1 e.symm) {C D : ℝ}
    (hjac : ∀ x, |(fderiv ℝ e x).det|≤C) (hD : 0≤D) (hd : ∀ x, ‖fderiv ℝ e.symm x‖ ≤ D) :
    ZeroTraceTrial (e '' K) p (u ∘ e.symm) (transportedField e G) := by
  have hmap := map_inverse_le he hjac
  have hp0 := zero_lt_one.trans_le hp
  obtain ⟨hu,hG,f,hf,hfu,hfG⟩ := hz
  have hc (i : ℕ) : HasCompactSupport (f i) := hK.of_isClosed_subset (isClosed_tsupport _) ((hf i).2.trans interior_subset)
  have h1 : Strong p f u := ⟨fun i => (hf i).1.continuous.memLp_of_hasCompactSupport (hc i),hu,hfu⟩
  have h2 : Strong p (fun i => fderiv ℝ (f i)) G := ⟨fun i => ((hf i).1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport ((hc i).fderiv ℝ),hG,hfG⟩
  have hv := strong_transport hp0 e.symm.continuous.measurable hmap h1
  have hg := strong_transport hp0 e.symm.continuous.measurable hmap h2
  let A (x : Plane) (a : Plane →L[ℝ] ℝ) := a.comp (fderiv ℝ e.symm x)
  have hd' (x : Plane) (a b : Plane →L[ℝ] ℝ) : ‖A x a-A x b‖ ≤ D*‖a-b‖ := by
    change ‖(a-b).comp (fderiv ℝ e.symm x)‖ ≤ _
    exact ((a-b).opNorm_comp_le _).trans (by rw [mul_comm D]; exact mul_le_mul_of_nonneg_left (hd x) (norm_nonneg _))
  have hG' := hg.field A hD (fun _ => ContinuousLinearMap.zero_comp _) hd' (fun g hm =>
    (continuous_fst.clm_comp continuous_snd).comp_aestronglyMeasurable
      (hm.prodMk (measurable_fderiv ℝ (e.symm : Plane → Plane)).aestronglyMeasurable))
  have hs (i : ℕ) : ContDiff ℝ 1 (f i ∘ e.symm) := ((hf i).1.of_le (by simp)).comp hinv
  have ht (i : ℕ) : tsupport (f i ∘ e.symm) = e '' tsupport (f i) := by
    rw [tsupport_comp_eq_preimage,e.image_eq_preimage_symm]
  have hcs (i : ℕ) : HasCompactSupport (f i ∘ e.symm) := by
    change IsCompact (tsupport _); rw [ht]; exact (hc i).image e.continuous
  have hts (i : ℕ) : tsupport (f i ∘ e.symm) ⊆ interior (e '' K) := by
    rw [ht,←e.image_interior]; exact image_mono (hf i).2
  have htrial (i : ℕ) : ZeroTraceTrial (e '' K) p (f i ∘ e.symm) (transportedField e (fderiv ℝ (f i))) := by
    obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hcs i) (hs i) one_ne_zero
    have hg' : fderiv ℝ (f i ∘ e.symm) = transportedField e (fderiv ℝ (f i)) := funext fun x =>
      fderiv_comp _ ((hf i).1.differentiable (by simp) _) (hinv.differentiable one_ne_zero x)
    rw [←hg']
    exact zeroTrace_of_piecewise hL (hcs i) (hts i)
      (.of_forall fun _ => ⟨f i ∘ e.symm,hs i,hcs i,EventuallyEq.rfl⟩) hp0
  exact zeroTrace_of_limit (hK.image e.continuous) hp htrial hv.mem hG'.mem hv.lim hG'.lim

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Filter Function MeasureTheory Metric

open scoped Topology ENNReal NNReal ContDiff

open OMA.S_arxiv_2011_07244

namespace BlaschkeLebesgue.ShapeVariation

noncomputable def dilation (a : Plane) (s : ℝ) (hs : s ≠ 0) : Plane ≃ₜ Plane where
  toFun x := a+s • (x-a)
  invFun x := a+s⁻¹ • (x-a)
  left_inv x := by simp [smul_smul,hs]
  right_inv x := by simp [smul_smul,hs]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem dilation_fderiv (a : Plane) {s : ℝ} (hs : s ≠ 0) (x : Plane) :
    fderiv ℝ (dilation a s hs) x = s • ContinuousLinearMap.id ℝ Plane := by
  exact (((hasFDerivAt_id x).sub_const a).const_smul s |>.const_add a).fderiv

theorem dilation_inverse_fderiv (a : Plane) {s : ℝ} (hs : s ≠ 0) (x : Plane) :
    fderiv ℝ (dilation a s hs).symm x = s⁻¹ • ContinuousLinearMap.id ℝ Plane :=
  dilation_fderiv a (inv_ne_zero hs) x

theorem dilation_det (a : Plane) {s : ℝ} (hs : s ≠ 0) (x : Plane) :
    |(fderiv ℝ (dilation a s hs) x).det| = s^2 := by
  rw [dilation_fderiv,ContinuousLinearMap.det,ContinuousLinearMap.toLinearMap_smul,LinearMap.det_smul]
  simp [Plane,abs_of_nonneg (sq_nonneg s)]

theorem dilation_interior {L : Set Plane} (hL : Convex ℝ L) {a : Plane} (ha : a∈interior L)
    {s : ℝ} (hs : 0<s) (h1 : s<1) : dilation a s hs.ne' '' L ⊆ interior L := by
  rintro _ ⟨x,hx,rfl⟩
  have h := hL.add_smul_sub_mem_interior hx ha (show 1-s ∈ Ioc (0:ℝ) 1 from ⟨by linarith,by linarith⟩)
  convert h using 1
  change a+s • (x-a)=x+(1-s) • (a-x)
  module

theorem dilation_compact_union (a : Plane) {B : Set Plane} (hc : IsCompact B) :
    ∃ S, IsCompact S ∧ ∀ s : ℝ, ∀ hs : 0<s, s≤1 → dilation a s hs.ne' '' B ⊆ S := by
  let F (z : ℝ × Plane) := a+z.1 • (z.2-a)
  refine ⟨F '' (Icc 0 1 ×ˢ B),(isCompact_Icc.prod hc).image (by dsimp [F]; fun_prop),?_⟩
  rintro s hs h1 _ ⟨x,hx,rfl⟩
  exact ⟨(s,x),⟨⟨hs.le,h1⟩,hx⟩,rfl⟩

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Filter Function MeasureTheory Metric

open scoped Topology ENNReal NNReal

open OMA.S_arxiv_2011_07244 BlaschkeLebesgue.MixedBoundaryTests

namespace BlaschkeLebesgue.ShapeVariation

theorem compact_moving_coordinates {E : Type} [NormedAddCommGroup E] {p : ℝ} (hp : 0<p)
    (f : Plane → E) (hf : Continuous f) (hc : HasCompactSupport f)
    (T : ℕ → Plane → Plane) (hm : ∀ i, Continuous (T i)) (ht : ∀ x, Tendsto (fun i => T i x) atTop (𝓝 x))
    {S : Set Plane} (hS : IsCompact S) (hpre : ∀ i, (T i) ⁻¹' tsupport f ⊆ S) :
    Tendsto (fun i => lpNorm (f ∘ T i-f) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  let B := S ∪ tsupport f
  have hB := hS.union hc
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuous hf
  let g := B.indicator (fun _ => (1:ℝ))
  have hg : MemLp g (ENNReal.ofReal p) volume := memLp_indicator_const _ hB.measurableSet 1 (Or.inr hB.measure_lt_top.ne)
  apply dominated_lp_zero hp (fun i => ((hf.comp (hm i)).sub hf).aestronglyMeasurable) hg (C := 2*(max 0 M)) (by positivity)
  · intro i
    apply Eventually.of_forall; intro x
    by_cases hx : x∈B
    · simp only [g,indicator_of_mem hx,norm_one,mul_one,Pi.sub_apply,comp_apply]
      exact (norm_sub_le _ _).trans (by linarith [hM (T i x),hM x,le_max_right 0 M])
    · have hxa : x ∉ tsupport f := fun h => hx (Or.inr h)
      have hxb : T i x ∉ tsupport f := fun h => hx (Or.inl (hpre i h))
      simp [g,hx,image_eq_zero_of_notMem_tsupport hxa,image_eq_zero_of_notMem_tsupport hxb]
  · exact .of_forall fun x => by simpa only [Pi.sub_apply,comp_apply,sub_self] using ((hf.tendsto x).comp (ht x)).sub_const (f x)

theorem moving_coordinates {E : Type} [NormedAddCommGroup E] {p C : ℝ} (hp : 1≤p)
    {f : ℕ → Plane → E} {u : Plane → E} (hu : Strong p f u)
    (hf : ∀ i, Continuous (f i)) (hc : ∀ i, HasCompactSupport (f i))
    (T : ℕ → Plane → Plane) (hm : ∀ i, Continuous (T i)) (ht : ∀ x, Tendsto (fun i => T i x) atTop (𝓝 x))
    (hpre : ∀ i, ∃ S, IsCompact S ∧ ∀ j, (T j) ⁻¹' tsupport (f i) ⊆ S)
    (hmap : ∀ i, Measure.map (T i) volume ≤ ENNReal.ofReal C • volume) :
    Strong p (fun i => u ∘ T i) u := by
  let q := ENNReal.ofReal p
  let D := (ENNReal.ofReal C ^ p⁻¹).toReal
  have hp0 := zero_lt_one.trans_le hp
  have hD : 0≤D := ENNReal.toReal_nonneg
  have hM (i : ℕ) {g : Plane → E} (hg : MemLp g q volume) := transport_lp_bound hp0 (hm i).measurable (hmap i) hg
  refine ⟨fun i => (hM i hu.mem).1,hu.mem,?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hs : 0<ε/(2*(D+1)) := by positivity
  obtain ⟨k,hk⟩ := (hu.lim.eventually_lt_const hs).exists
  obtain ⟨S,hS,hpre'⟩ := hpre k
  have hmid := compact_moving_coordinates hp0 (f k) (hf k) (hc k) T hm ht hS hpre'
  filter_upwards [hmid.eventually_lt_const (half_pos hε)] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg lpNorm_nonneg]
  have h1 := lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub (h := u) (hM i hu.mem).1 (hM i (hu.seq_mem k)).1 (ENNReal.one_le_ofReal.mpr hp)
  have h2 := lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub (h := u) (hM i (hu.seq_mem k)).1 (hu.seq_mem k) (ENNReal.one_le_ofReal.mpr hp)
  have h3 := (hM i (hu.mem.sub (hu.seq_mem k))).2
  change lpNorm (u ∘ T i-f k ∘ T i) q volume ≤ D*lpNorm (u-f k) q volume at h3
  rw [lpNorm_sub_comm u (f k)] at h3
  change lpNorm (f k-u) q volume < ε/(2*(D+1)) at hk
  rw [lt_div_iff₀ (by positivity : 0<2*(D+1))] at hk
  change lpNorm (f k ∘ T i-f k) q volume < ε/2 at hi
  change lpNorm (u ∘ T i-u) q volume < ε
  nlinarith

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Filter Function MeasureTheory Metric

open scoped Topology ENNReal NNReal ContDiff

open OMA.S_arxiv_2011_07244 BlaschkeLebesgue.MixedBoundaryTests

namespace BlaschkeLebesgue.ShapeVariation

theorem strong_comp_moving {p C : ℝ} (hp : 1≤p) (hC : 0≤C)
    {g : ℕ → Plane → Plane →L[ℝ] ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hg : Strong p g G)
    (B : ℕ → Plane → Plane →L[ℝ] Plane) (hm : ∀ i, Measurable (B i))
    (hb : ∀ i x, ‖B i x‖≤C) (ht : ∀ x, Tendsto (fun i => B i x) atTop (𝓝 (ContinuousLinearMap.id ℝ Plane))) :
    Strong p (fun i x => (g i x).comp (B i x)) G := by
  let a (i : ℕ) (v : Plane → Plane →L[ℝ] ℝ) (x : Plane) := (v x).comp (B i x)
  have ha (i : ℕ) {v : Plane → Plane →L[ℝ] ℝ} (hv : MemLp v (ENNReal.ofReal p) volume) :
      MemLp (a i v) (ENNReal.ofReal p) volume :=
    hv.of_le_mul ((continuous_fst.clm_comp continuous_snd).comp_aestronglyMeasurable (hv.1.prodMk (hm i).aestronglyMeasurable))
      (.of_forall fun x => ((v x).opNorm_comp_le _).trans (by rw [mul_comm C]; exact mul_le_mul_of_nonneg_left (hb i x) (norm_nonneg _)))
  have hfix : Tendsto (fun i => lpNorm (a i G-G) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
    apply dominated_lp_zero (zero_lt_one.trans_le hp) (fun i => ((ha i hg.mem).sub hg.mem).1) hg.mem (C := C+1) (by positivity)
    · intro i; apply Eventually.of_forall; intro x
      have H := ((G x).opNorm_comp_le (B i x)).trans (mul_le_mul_of_nonneg_left (hb i x) (norm_nonneg _))
      exact (norm_sub_le ((G x).comp (B i x)) (G x)).trans (by nlinarith)
    · apply Eventually.of_forall; intro x
      have h := ((continuous_const (y := G x)).clm_comp continuous_id).continuousAt.tendsto.comp (ht x)
      change Tendsto (fun i => (G x).comp (B i x)) _ (𝓝 ((G x).comp (ContinuousLinearMap.id ℝ Plane))) at h
      rw [ContinuousLinearMap.comp_id] at h
      change Tendsto (fun j => (G x).comp (B j x)-G x) _ (𝓝 0)
      exact (sub_self (G x)) ▸ h.sub_const (G x)
  refine ⟨fun i => ha i (hg.seq_mem i),hg.mem,?_⟩
  apply squeeze_zero (fun _ => lpNorm_nonneg) _ (by simpa only [mul_zero,add_zero] using (hg.lim.const_mul C).add hfix)
  intro i
  apply (lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub (ha i (hg.seq_mem i)) (ha i hg.mem) (ENNReal.one_le_ofReal.mpr hp)).trans
  apply add_le_add _ le_rfl
  apply norm_control hC ((hg.seq_mem i).sub hg.mem) ((ha i (hg.seq_mem i)).sub (ha i hg.mem)).1
  exact .of_forall fun x => ((g i x-G x).opNorm_comp_le (B i x)).trans
    (by rw [mul_comm C]; exact mul_le_mul_of_nonneg_left (hb i x) (norm_nonneg _))

theorem ZeroTraceTrial.moving_transport {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1≤p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (e : ℕ → Plane ≃ₜ Plane) {C D : ℝ} (hD : 0≤D)
    (hmap : ∀ i, Measure.map (e i).symm volume ≤ ENNReal.ofReal C • volume)
    (ht : ∀ x, Tendsto (fun i => (e i).symm x) atTop (𝓝 x))
    (hpre : ∀ B : Set Plane, IsCompact B → ∃ S, IsCompact S ∧ ∀ i, ((e i).symm ⁻¹' B) ⊆ S)
    (hb : ∀ i x, ‖fderiv ℝ (e i).symm x‖≤D)
    (hd : ∀ x, Tendsto (fun i => fderiv ℝ (e i).symm x) atTop (𝓝 (ContinuousLinearMap.id ℝ Plane))) :
    Strong p (fun i => u ∘ (e i).symm) u ∧ Strong p (fun i => transportedField (e i) G) G := by
  obtain ⟨hu,hG,f,hf,hfu,hfG⟩ := hz
  have hc (i : ℕ) : HasCompactSupport (f i) := hK.of_isClosed_subset (isClosed_tsupport _) ((hf i).2.trans interior_subset)
  have h1 (i : ℕ) := (hf i).1.continuous
  have h2 (i : ℕ) := (hf i).1.continuous_fderiv (by simp)
  have hVale : Strong p f u := ⟨fun i => (h1 i).memLp_of_hasCompactSupport (hc i),hu,hfu⟩
  have hGrad : Strong p (fun i => fderiv ℝ (f i)) G := ⟨fun i => (h2 i).memLp_of_hasCompactSupport ((hc i).fderiv ℝ),hG,hfG⟩
  exact ⟨moving_coordinates hp hVale h1 hc _ (fun i => (e i).symm.continuous) ht (fun i => hpre _ (hc i)) hmap,
    strong_comp_moving hp hD (moving_coordinates hp hGrad h2 (fun i => (hc i).fderiv ℝ) _ (fun i => (e i).symm.continuous)
      ht (fun i => hpre _ ((hc i).fderiv ℝ)) hmap) _ (fun i => measurable_fderiv ℝ _) hb hd⟩

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Filter Function MeasureTheory Metric

open scoped Topology ENNReal NNReal ContDiff

open OMA.S_arxiv_2011_07244 BlaschkeLebesgue.MixedBoundaryTests

namespace BlaschkeLebesgue.ShapeVariation

theorem ZeroTraceTrial.on_convex_support {K L : Set Plane} (hK : IsCompact K) (hL : IsCompact L)
    (hc : Convex ℝ L) (hi : (interior L).Nonempty) {p : ℝ} (hp : 1≤p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G) (hum : Measurable u)
    (hu : ∀ᵐ x, x∉L → u x=0) : ZeroTraceTrial L p u G := by
  obtain ⟨a,ha⟩ := hi
  let c (i : ℕ) : ℝ := 1+1/((i:ℝ)+1)
  have hcg (i : ℕ) : 1<c i := by dsimp [c]; linarith [show 0<1/((i:ℝ)+1) by positivity]
  have hcb (i : ℕ) : c i≤2 := by
    dsimp [c]; have h : 1/((i:ℝ)+1)≤1 := by rw [div_le_iff₀ (by positivity)]; simp
    linarith
  have hclim : Tendsto c atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1:ℝ)
  let s (i : ℕ) := (c i)⁻¹
  have hs (i : ℕ) : 0<s i := inv_pos.mpr (zero_lt_one.trans (hcg i))
  have h1 (i : ℕ) : s i < 1 := (inv_lt_one₀ (zero_lt_one.trans (hcg i))).mpr (hcg i)
  let e (i : ℕ) := dilation a (s i) (hs i).ne'
  have hd (i : ℕ) : Differentiable ℝ (e i) := by change Differentiable ℝ (fun x : Plane => a+s i • (x-a)); fun_prop
  have hinv (i : ℕ) : ContDiff ℝ 1 (e i).symm := by change ContDiff ℝ 1 (fun x : Plane => a+(s i)⁻¹ • (x-a)); fun_prop
  have hj (i : ℕ) (x : Plane) : |(fderiv ℝ (e i) x).det|≤1 := by
    rw [dilation_det]; nlinarith [sq_nonneg (1-s i),mul_nonneg (hs i).le (sub_nonneg.mpr (h1 i).le)]
  have hmap (i : ℕ) := map_inverse_le (hd i) (hj i)
  have hder (i : ℕ) (x : Plane) : fderiv ℝ (e i).symm x = c i • ContinuousLinearMap.id ℝ Plane := by
    rw [dilation_inverse_fderiv]; simp [s]
  have hB (i : ℕ) (x : Plane) : ‖fderiv ℝ (e i).symm x‖ ≤ 2 := by
    rw [hder,norm_smul,ContinuousLinearMap.norm_id,mul_one,Real.norm_of_nonneg (zero_lt_one.trans (hcg i)).le]; exact hcb i
  have hw := hz.moving_transport hK hp e zero_le_two hmap
    (fun x => by
      change Tendsto (fun i => a+(c i)⁻¹⁻¹ • (x-a)) _ _
      simpa only [inv_inv,one_smul,add_sub_cancel] using (hclim.smul_const (x-a)).const_add a)
    (fun B hB => by
      obtain ⟨S,hS,hSB⟩ := dilation_compact_union a hB
      exact ⟨S,hS,fun i => by rw [←(e i).image_eq_preimage_symm]; exact hSB _ (hs i) (h1 i).le⟩)
    hB (fun x => by simpa only [hder,one_smul] using hclim.smul_const (ContinuousLinearMap.id ℝ Plane))
  have hG := hz.zero_level hK hp hum
  have htarget (i : ℕ) : ZeroTraceTrial L p (u ∘ (e i).symm) (transportedField (e i) G) := by
    have ht := hz.transport hK hp (e i) (hd i) (hinv i) (hj i) zero_le_two (hB i)
    apply ht.localize (hK.image (e i).continuous) hp (hL.image (e i).continuous) (dilation_interior hc ha (hs i) (h1 i))
    have hq : Measure.QuasiMeasurePreserving ((e i).symm : Plane → Plane) volume volume :=
      ⟨(e i).symm.continuous.measurable,Measure.absolutelyContinuous_of_le_smul (hmap i)⟩
    filter_upwards [hq.ae hu,hq.ae hG] with x hx hg
    intro hx'
    have hy : (e i).symm x∉L := by simpa only [(e i).image_eq_preimage_symm,mem_preimage] using hx'
    exact ⟨hx hy,by simp only [transportedField,hg (hx hy),ContinuousLinearMap.zero_comp]⟩
  exact zeroTrace_of_limit hL hp htarget hz.1 hz.2.1 hw.1.lim hw.2.lim

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Filter Function MeasureTheory Metric Topology

open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation

namespace BlaschkeLebesgue.ExchangeTests

noncomputable def amount (χ a b : Plane→ℝ) (x : Plane) := χ x*max 0 (b x-a x)

noncomputable def amountG (χ a b : Plane→ℝ) (A B : Plane→Plane→L[ℝ]ℝ) (x : Plane) :=
  χ x • {y | 0<b y-a y}.indicator (B-A) x + max 0 (b x-a x) • fderiv ℝ χ x

theorem amount_measurable {χ a b : Plane→ℝ} (hc : Measurable χ) (ha : Measurable a) (hb : Measurable b) :
    Measurable (amount χ a b) := hc.mul (measurable_const.max (hb.sub ha))

theorem amount_trial {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1≤p)
    {χ a b : Plane→ℝ} {A B : Plane→Plane→L[ℝ]ℝ} (ha : ZeroTraceTrial K p a A) (hb : ZeroTraceTrial K p b B)
    (hma : Measurable a) (hmb : Measurable b) (hc : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) :
    ZeroTraceTrial K p (amount χ a b) (amountG χ a b A B) :=
  ((hb.sub hK hp ha).posPart hK hp (hmb.sub hma)).mul_smooth hK hp hc hk

theorem permutation {χ a b : Plane→ℝ} {A B : Plane→Plane→L[ℝ]ℝ}
    (hb : ∀ x, χ x∈Icc 0 1) (ho : ∀ᵐ x, χ x≠0 → χ x≠1 → b x≤a x) :
    ∀ᵐ x, (amount χ a b x=0 ∧ amountG χ a b A B x=0) ∨
      (amount χ a b x=b x-a x ∧ amountG χ a b A B x=B x-A x) := by
  filter_upwards [ho] with x hx
  by_cases hs : 0<b x-a x
  · by_cases h0 : χ x=0
    · have hD : fderiv ℝ χ x=0 := IsLocalMin.fderiv_eq_zero
        (.of_forall fun t => h0 ▸ (hb t).1)
      exact Or.inl ⟨by simp [amount,h0],by simp [amountG,h0,hD]⟩
    · have h1 : χ x=1 := by_contra fun h => (not_lt_of_ge (hx h0 h)) (sub_pos.mp hs)
      have hD : fderiv ℝ χ x=0 := IsLocalMax.fderiv_eq_zero
        (.of_forall fun t => h1 ▸ (hb t).2)
      exact Or.inr ⟨by simp [amount,h1,max_eq_right hs.le],
        by simp only [amountG,h1,hD,indicator_of_mem (show x∈{y | 0<b y-a y} from hs),one_smul,smul_zero,add_zero,Pi.sub_apply]⟩
  · exact Or.inl ⟨by simp [amount,max_eq_left (le_of_not_gt hs)],by simp only [amountG,max_eq_left (le_of_not_gt hs),smul_zero,zero_smul,add_zero,
      indicator_of_notMem (show x∉{y | 0<b y-a y} from hs)]⟩

theorem conserve {χ a b : Plane→ℝ} {A B : Plane→Plane→L[ℝ]ℝ}
    (hb : ∀ x, χ x∈Icc 0 1) (ho : ∀ᵐ x, χ x≠0 → χ x≠1 → b x≤a x)
    (J : Plane→ℝ→(Plane→L[ℝ]ℝ)→ℝ) :
    ∀ᵐ x, J x ((a+amount χ a b) x) ((A+amountG χ a b A B) x)+
      J x ((b-amount χ a b) x) ((B-amountG χ a b A B) x) =
      J x (a x) (A x)+J x (b x) (B x) := by
  filter_upwards [permutation (A := A) (B := B) hb ho] with x hx
  rcases hx with ⟨h,hg⟩|⟨h,hg⟩
  · simp [Pi.add_apply,Pi.sub_apply,h,hg]
  · simp only [Pi.add_apply,Pi.sub_apply,h,hg,add_sub_cancel,sub_sub_cancel]
    abel_nf

private theorem mono_trial {K L : Set Plane} (hKL : K⊆L) {p : ℝ} {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ}
    (h : ZeroTraceTrial K p u G) : ZeroTraceTrial L p u G := by
  obtain ⟨hu,hG,f,hf,h1,h2⟩ := h
  exact ⟨hu,hG,f,fun i => ⟨(hf i).1,(hf i).2.trans (interior_mono hKL)⟩,h1,h2⟩

theorem admissible {K L O S : Set Plane} (hK : IsCompact K) (hL : IsCompact L)
    (hcvK : Convex ℝ K) (hcvL : Convex ℝ L) (hinK : (interior K).Nonempty) (hinL : (interior L).Nonempty)
    (hSO : S⊆O) (hagree : ∀ x∈O, x∈K ↔ x∈L)
    {p : ℝ} (hp : 1≤p) {u b : Plane→ℝ} {G B : Plane→Plane→L[ℝ]ℝ}
    (hz : ZeroTraceTrial K p u G) (hb : ZeroTraceTrial L p b B)
    (hu : Measurable u) (hbm : Measurable b) (hnnu : ∀ᵐ x, 0≤u x) (hnnb : ∀ᵐ x, 0≤b x)
    (e : Plane ≃ₜ Plane) (he : ContDiff ℝ 1 e) (hinv : ContDiff ℝ 1 e.symm)
    {C D : ℝ} (hj : ∀ x, |(fderiv ℝ e x).det|≤C) (hji : ∀ x, |(fderiv ℝ e.symm x).det|≤C)
    (hD : 0≤D) (hd : ∀ x, ‖fderiv ℝ e x‖≤D) (hdi : ∀ x, ‖fderiv ℝ e.symm x‖≤D)
    (hfix : ∀ x∉S, e x=x) (hinc : K⊆e '' K)
    {χ : Plane→ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχO : tsupport χ⊆O)
    (hχS : ∀ x∈S, χ x=1) :
    let a := u ∘ e
    let A := transportedField e.symm G
    let h := amount χ a b
    let H := amountG χ a b A B
    ZeroTraceTrial K p (a+h) (A+H) ∧ ZeroTraceTrial L p ((b-h) ∘ e.symm) (transportedField e (B-H)) := by
  let a := u ∘ e
  let A := transportedField e.symm G
  let h := amount χ a b
  let H := amountG χ a b A B
  let K' := e.symm '' K
  let J := K' ∪ L
  have heq : Measure.QuasiMeasurePreserving (e : Plane→Plane) volume volume :=
    ⟨e.continuous.measurable,Measure.absolutelyContinuous_of_le_smul (map_inverse_le (T := e.symm) (hinv.differentiable one_ne_zero) hji)⟩
  have hiq : Measure.QuasiMeasurePreserving (e.symm : Plane→Plane) volume volume :=
    ⟨e.symm.continuous.measurable,Measure.absolutelyContinuous_of_le_smul (map_inverse_le (he.differentiable one_ne_zero) hj)⟩
  have hK' : IsCompact K' := hK.image e.symm.continuous
  have hJ : IsCompact J := hK'.union hL
  have hZa : ZeroTraceTrial K' p a A := hz.transport hK hp e.symm (hinv.differentiable one_ne_zero) he hji hD hd
  have haJ : ZeroTraceTrial J p a A := mono_trial subset_union_left hZa
  have hbJ : ZeroTraceTrial J p b B := mono_trial subset_union_right hb
  have ham : Measurable a := hu.comp e.continuous.measurable
  have hhm : Measurable h := amount_measurable hχ.continuous.measurable ham hbm
  have hZ := amount_trial hJ hp haJ hbJ ham hbm hχ hχc
  have hu0 := hz.vanishes hK (zero_lt_one.trans_le hp)
  have hb0 := hb.vanishes hL (zero_lt_one.trans_le hp)
  have hKsub : K'⊆K := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hxy⟩ := hinc hx
    simpa only [←hxy,e.symm_apply_apply] using hy
  have ha0 := hZa.vanishes hK' (zero_lt_one.trans_le hp)
  have hSmap {x : Plane} (hx : x∈S) : e x∈S := by
    by_contra hn
    exact hn (by rw [e.injective (hfix (e x) hn)]; exact hx)
  constructor
  · apply (haJ.add hJ hp hZ).on_convex_support hJ hK hcvK hinK hp (ham.add hhm)
    filter_upwards [ha0,hb0] with x hx hy hnot
    have hax := (hx (fun hi => hnot (hKsub (interior_subset hi)))).1
    by_cases hχ0 : χ x=0
    · simp [amount,hax,hχ0]
    · have hxo := hχO (subset_tsupport _ hχ0)
      have hbx := (hy (fun hi => hnot ((hagree x hxo).mpr (interior_subset hi)))).1
      simp [amount,hax,hbx]
  · have hQ := hbJ.sub hJ hp hZ
    have hQt := hQ.transport hJ hp e (he.differentiable one_ne_zero) hinv hj hD hdi
    apply hQt.on_convex_support (hJ.image e.continuous) hL hcvL hinL hp ((hbm.sub hhm).comp e.symm.continuous.measurable)
    have hzQ : ∀ᵐ x, e x∉L → (b-h) x=0 := by
      filter_upwards [heq.ae hu0,hb0,heq.ae hnnu,hnnb] with x hx hy hnn hnn' hnot
      by_cases hxs : x∈S
      · have hxo := hSO (hSmap hxs)
        have hax : a x=0 := (hx (fun hi => hnot ((hagree _ hxo).mp (interior_subset hi)))).1
        simp [h,amount,hχS x hxs,hax,max_eq_right hnn']
      · have hbx := (hy (fun hi => hnot (by rw [hfix x hxs]; exact interior_subset hi))).1
        have hax : 0≤a x := hnn
        simp [h,amount,hbx,max_eq_left (neg_nonpos.mpr hax)]
    filter_upwards [hiq.ae hzQ] with y hy hnot
    exact hy (by simpa only [e.apply_symm_apply] using hnot)

theorem cutoff_order {S O : Set Plane} {e : Plane ≃ₜ Plane} {χ u b : Plane→ℝ}
    (hfix : ∀ x∉S, e x=x) (hs : ∀ x∈S, χ x=1) (ho : tsupport χ⊆O)
    (hord : ∀ᵐ x, x∈O → b x≤u x) :
    ∀ᵐ x, χ x≠0 → χ x≠1 → b x≤(u ∘ e) x := by
  filter_upwards [hord] with x hx h0 h1
  rw [comp_apply,hfix x (fun h => h1 (hs x h))]
  exact hx (ho (subset_tsupport _ h0))

end BlaschkeLebesgue.ExchangeTests

end

section

open Set Filter Function MeasureTheory Metric Topology

open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.GroundStateConvexity

namespace BlaschkeLebesgue.ExchangeTests

theorem transport_energy (T : Deformation) (p lam : ℝ) (u : Plane→ℝ) (G : Plane→Plane→L[ℝ]ℝ) :
    signedEnergy p lam (u ∘ T.map.symm) (transportedField T.map G) = T.materialEnergy p lam u G := by
  rw [signedEnergy,Deformation.materialEnergy,T.change_variables (fun y => ‖transportedField T.map G y‖^p),
    T.change_variables (fun y => |(u ∘ T.map.symm) y|^p)]
  simp only [transportedField,comp_apply,T.map.symm_apply_apply,Deformation.inverseSpatial]

theorem pullback_energy (T : Deformation) (he : Differentiable ℝ T.map) (hi : Differentiable ℝ T.map.symm)
    (p lam : ℝ) (u : Plane→ℝ) (G : Plane→Plane→L[ℝ]ℝ) :
    T.materialEnergy p lam (u ∘ T.map) (transportedField T.map.symm G)=signedEnergy p lam u G := by
  rw [←transport_energy]
  have h1 : (u ∘ T.map) ∘ T.map.symm=u := funext fun x => congrArg u (T.map.apply_symm_apply x)
  rw [h1]
  congr 1
  funext y
  have h := ((he (T.map.symm y)).hasFDerivAt.comp y (hi y).hasFDerivAt).fderiv
  rw [show T.map ∘ T.map.symm=id from funext T.map.apply_symm_apply,fderiv_id] at h
  simp only [transportedField,Homeomorph.symm_symm,T.map.apply_symm_apply,ContinuousLinearMap.comp_assoc,
    ←h,ContinuousLinearMap.comp_id]

private lemma material_integrable (T : Deformation) {C D p : ℝ} (hp : 0<p)
    (hj : ∀ x, T.jac x ≤ C) (_hD : 0≤D) (hd : ∀ x, ‖T.inverseSpatial x‖ ≤ D)
    {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ} (hu : MemLp u (ENNReal.ofReal p) volume)
    (hG : MemLp G (ENNReal.ofReal p) volume) :
    Integrable (fun x => T.jac x*‖(G x).comp (T.inverseSpatial x)‖^p) ∧
    Integrable (fun x => T.jac x*|u x|^p) := by
  have hi : Measurable T.inverseSpatial := (measurable_fderiv ℝ (T.map.symm : Plane→Plane)).comp T.map.continuous.measurable
  have hm : MemLp (fun x => (G x).comp (T.inverseSpatial x)) (ENNReal.ofReal p) volume :=
    hG.of_le_mul ((continuous_fst.clm_comp continuous_snd).comp_aestronglyMeasurable (hG.1.prodMk hi.aestronglyMeasurable))
      (.of_forall fun x => ((G x).opNorm_comp_le _).trans <| by
        rw [mul_comm D]; exact mul_le_mul_of_nonneg_left (hd x) (norm_nonneg _))
  have hB : ∀ᵐ x, ‖T.jac x‖≤C := .of_forall fun x => (Real.norm_of_nonneg (abs_nonneg _)).le.trans (hj x)
  have hmass : Integrable (fun x => |u x|^p) := by simpa only [Real.norm_eq_abs] using energy_integrable hp hu
  exact ⟨(energy_integrable hp hm).bdd_mul T.measurable_jac.aestronglyMeasurable hB,
    hmass.bdd_mul T.measurable_jac.aestronglyMeasurable hB⟩

private theorem integral_sum {a b c d : Plane→ℝ} (ha : Integrable a) (hb : Integrable b)
    (hc : Integrable c) (hd : Integrable d) (he : ∀ᵐ x, a x+b x=c x+d x) :
    (∫ x, a x)+(∫ x, b x)=(∫ x, c x)+(∫ x, d x) := by
  rw [←integral_add ha hb,←integral_add hc hd]
  exact integral_congr_ae he

private lemma paired_sub {a b c d e f g h : ℝ} (t : ℝ) (h1 : a+c=e+g) (h2 : b+d=f+h) :
    (a-t*b)+(c-t*d)=(e-t*f)+(g-t*h) := by linear_combination h1-t*h2

private theorem paired_energy (T : Deformation) {C D p : ℝ} (hp : 0<p) (lam : ℝ)
    (hj : ∀ x, T.jac x ≤ C) (hD : 0≤D) (hd : ∀ x, ‖T.inverseSpatial x‖ ≤ D)
    {a b w q : Plane→ℝ} {A B W Q : Plane→Plane→L[ℝ]ℝ}
    (ha : MemLp a (ENNReal.ofReal p) volume) (hA : MemLp A (ENNReal.ofReal p) volume)
    (hb : MemLp b (ENNReal.ofReal p) volume) (hB : MemLp B (ENNReal.ofReal p) volume)
    (hw : MemLp w (ENNReal.ofReal p) volume) (hW : MemLp W (ENNReal.ofReal p) volume)
    (hq : MemLp q (ENNReal.ofReal p) volume) (hQ : MemLp Q (ENNReal.ofReal p) volume)
    (he : ∀ J : Plane→ℝ→(Plane→L[ℝ]ℝ)→ℝ, ∀ᵐ x, J x (w x) (W x)+J x (q x) (Q x)=J x (a x) (A x)+J x (b x) (B x)) :
    T.materialEnergy p lam w W + T.materialEnergy p lam q Q = T.materialEnergy p lam a A + T.materialEnergy p lam b B := by
  have h1 := material_integrable T hp hj hD hd hw hW
  have h2 := material_integrable T hp hj hD hd hq hQ
  have h3 := material_integrable T hp hj hD hd ha hA
  have h4 := material_integrable T hp hj hD hd hb hB
  apply paired_sub lam
  · exact integral_sum h1.1 h2.1 h3.1 h4.1 (he (fun x _ g => T.jac x*‖g.comp (T.inverseSpatial x)‖^p))
  · exact integral_sum h1.2 h2.2 h3.2 h4.2 (he (fun x v _ => T.jac x*|v|^p))

set_option maxHeartbeats 1400000 in
theorem material_conserve (T : Deformation) {C D p : ℝ} (hp : 0<p) (lam : ℝ)
    (hj : ∀ x, T.jac x ≤ C) (hD : 0≤D) (hd : ∀ x, ‖T.inverseSpatial x‖ ≤ D)
    {χ a b : Plane→ℝ} {A B : Plane→Plane→L[ℝ]ℝ}
    (hχ : ∀ x, χ x∈Icc 0 1) (ho : ∀ᵐ x, χ x≠0 → χ x≠1 → b x≤a x)
    (ha : MemLp a (ENNReal.ofReal p) volume) (hA : MemLp A (ENNReal.ofReal p) volume)
    (hb : MemLp b (ENNReal.ofReal p) volume) (hB : MemLp B (ENNReal.ofReal p) volume)
    (hh : MemLp (amount χ a b) (ENNReal.ofReal p) volume)
    (hH : MemLp (amountG χ a b A B) (ENNReal.ofReal p) volume) :
    T.materialEnergy p lam (a+amount χ a b) (A+amountG χ a b A B) +
      T.materialEnergy p lam (b-amount χ a b) (B-amountG χ a b A B) =
      T.materialEnergy p lam a A + T.materialEnergy p lam b B := by
  generalize H_eq : amountG χ a b A B = H at *
  generalize h_eq : amount χ a b = h at *
  have h1 := MemLp.add (f := a) (g := h) ha hh
  have h2 := MemLp.add (f := A) (g := H) hA hH
  have h3 := MemLp.sub (f := b) (g := h) hb hh
  have h4 := MemLp.sub (f := B) (g := H) hB hH
  apply paired_energy T hp lam hj hD hd ha hA hb hB h1 h2 h3 h4
  rw [←h_eq,←H_eq]
  exact conserve hχ ho

theorem outward_difference (T : Deformation) {K : Set Plane} (hK : IsCompact K)
    (hcv : Convex ℝ K) (hin : (interior K).Nonempty) {p : ℝ} (hp : 1≤p)
    {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ} (hz : ZeroTraceTrial K p u G)
    (hu : Measurable u) (hmin : signedEnergy p (firstEigenvalue K p) u G=0)
    (he : ContDiff ℝ 1 T.map) (hi : ContDiff ℝ 1 T.map.symm) {C D : ℝ}
    (hji : ∀ x, |(fderiv ℝ T.map.symm x).det|≤C) (hD : 0≤D) (hd : ∀ x, ‖fderiv ℝ T.map x‖≤D)
    (hinc : K⊆T.map '' K) :
    let a := u ∘ T.map
    let A := transportedField T.map.symm G
    T.materialEnergy p (firstEigenvalue K p) a A - signedEnergy p (firstEigenvalue K p) a A ≤ 0 := by
  let a := u ∘ T.map
  let A := transportedField T.map.symm G
  have ha : ZeroTraceTrial (T.map.symm '' K) p a A :=
    hz.transport hK hp _ (hi.differentiable one_ne_zero) he hji hD hd
  have hKsub : T.map.symm '' K⊆K := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hxy⟩ := hinc hx
    simpa only [←hxy,T.map.symm_apply_apply] using hy
  have haK := ha.on_convex_support (hK.image T.map.symm.continuous) hK hcv hin hp
    (hu.comp T.map.continuous.measurable) ((ha.vanishes (hK.image T.map.symm.continuous) (zero_lt_one.trans_le hp)).mono
      fun _ h hn => (h (fun hi' => hn (hKsub (interior_subset hi')))).1)
  have hv := sobolev_variational_inequality hK hp haK
  dsimp only
  rw [pullback_energy T (he.differentiable one_ne_zero) (hi.differentiable one_ne_zero),hmin]
  change 0-((∫ x, ‖A x‖^p)-firstEigenvalue K p*(∫ x, |a x|^p))≤0
  linarith only [hv]

theorem exchange_difference (T : Deformation) {K L O S : Set Plane} (hK : IsCompact K) (hL : IsCompact L)
    (hcK : Convex ℝ K) (hcL : Convex ℝ L) (hinK : (interior K).Nonempty) (hinL : (interior L).Nonempty)
    (hSO : S⊆O) (hagree : ∀ x∈O, x∈K ↔ x∈L) {p : ℝ} (hp : 1≤p)
    {u b : Plane→ℝ} {G B : Plane→Plane→L[ℝ]ℝ} (hu : ZeroTraceTrial K p u G) (hb : ZeroTraceTrial L p b B)
    (hum : Measurable u) (hbm : Measurable b) (hun : ∀ᵐ x, 0≤u x) (hbn : ∀ᵐ x, 0≤b x)
    (horder : ∀ᵐ x, x∈O → b x≤u x) (hlam : firstEigenvalue L p=firstEigenvalue K p)
    (hminu : signedEnergy p (firstEigenvalue K p) u G=0) (hminb : signedEnergy p (firstEigenvalue K p) b B=0)
    (he : ContDiff ℝ 1 T.map) (hi : ContDiff ℝ 1 T.map.symm) {C D : ℝ}
    (hj : ∀ x, T.jac x≤C) (hji : ∀ x, |(fderiv ℝ T.map.symm x).det|≤C) (hD : 0≤D)
    (hd : ∀ x, ‖fderiv ℝ T.map x‖≤D) (hdi : ∀ x, ‖fderiv ℝ T.map.symm x‖≤D)
    (hfix : ∀ x∉S, T.map x=x) (hinc : K⊆T.map '' K)
    {χ : Plane→ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχO : tsupport χ⊆O)
    (hχS : ∀ x∈S, χ x=1) (hχb : ∀ x, χ x∈Icc 0 1) :
    let a := u ∘ T.map
    let A := transportedField T.map.symm G
    let W := a+amount χ a b
    let WG := A+amountG χ a b A B
    T.materialEnergy p (firstEigenvalue K p) W WG - signedEnergy p (firstEigenvalue K p) W WG ≤
      T.materialEnergy p (firstEigenvalue K p) b B - signedEnergy p (firstEigenvalue K p) b B := by
  let a := u ∘ T.map
  let A := transportedField T.map.symm G
  let h := amount χ a b
  let H := amountG χ a b A B
  let W := a+h
  let WG := A+H
  let Q := b-h
  let QG := B-H
  let lam := firstEigenvalue K p
  obtain ⟨hW,hQ⟩ := admissible hK hL hcK hcL hinK hinL hSO hagree hp hu hb hum hbm hun hbn
    T.map he hi hj hji hD hd hdi hfix hinc hχ hχc hχO hχS
  have ha : ZeroTraceTrial (T.map.symm '' K) p a A := hu.transport hK hp _ (hi.differentiable one_ne_zero) he hji hD hd
  have hh : MemLp h (ENNReal.ofReal p) volume := by
    have h' := hW.1.sub ha.1
    change MemLp ((a+h)-a) _ _ at h'
    rwa [add_sub_cancel_left] at h'
  have hH : MemLp H (ENNReal.ofReal p) volume := by
    have h' := hW.2.1.sub ha.2.1
    change MemLp ((A+H)-A) _ _ at h'
    rwa [add_sub_cancel_left] at h'
  have hsum : T.materialEnergy p lam W WG + T.materialEnergy p lam Q QG =
      T.materialEnergy p lam a A+T.materialEnergy p lam b B :=
    material_conserve T (zero_lt_one.trans_le hp) lam hj hD (fun x => hdi (T.map x)) hχb
      (cutoff_order hfix hχS hχO horder) ha.1 ha.2.1 hb.1 hb.2.1 hh hH
  have ha0 : T.materialEnergy p lam a A=0 :=
    (pullback_energy T (he.differentiable one_ne_zero) (hi.differentiable one_ne_zero) p lam u G).trans hminu
  have hW0 : 0 ≤ signedEnergy p lam W WG := sub_nonneg.mpr (sobolev_variational_inequality hK hp hW)
  have hQ0 : 0≤T.materialEnergy p lam Q QG := by
    rw [←transport_energy]
    apply sub_nonneg.mpr
    rw [show lam=firstEigenvalue L p from hlam.symm]
    exact sobolev_variational_inequality hL hp hQ
  change T.materialEnergy p lam W WG - signedEnergy p lam W WG ≤ T.materialEnergy p lam b B - signedEnergy p lam b B
  change signedEnergy p lam b B=0 at hminb
  linarith only [hsum,ha0,hW0,hQ0,hminb]

end BlaschkeLebesgue.ExchangeTests

end

section

open Set Filter MeasureTheory Function

open scoped Topology ENNReal

open OMA.S_arxiv_2011_07244 BlaschkeLebesgue.MixedBoundaryTests

namespace BlaschkeLebesgue.ShapeVariation

theorem strong_sign_cut {V : Type} [NormedAddCommGroup V] {p : ℝ} (hp : 1 ≤ p)
    {G : ℕ → Plane → V} {H : Plane → V} (hG : Strong p G H)
    {f : ℕ → Plane → ℝ} {u : Plane → ℝ} (hf : ∀ j, Measurable (f j)) (hu : Measurable u)
    (ht : ∀ᵐ x, Tendsto (fun j => f j x) atTop (𝓝 (u x)))
    (hz : ∀ᵐ x, u x=0 → H x=0) :
    Strong p (fun j => {x | 0 < f j x}.indicator (G j)) ({x | 0 < u x}.indicator H) := by
  let s (j : ℕ) := {x | 0 < f j x}
  let B := {x | 0 < u x}
  have hs (j : ℕ) : MeasurableSet (s j) := measurableSet_lt measurable_const (hf j)
  have hB : MeasurableSet B := measurableSet_lt measurable_const hu
  have hi {g : Plane → V} (hg : MemLp g (ENNReal.ofReal p) volume) {S : Set Plane} (hS : MeasurableSet S) :
      MemLp (S.indicator g) (ENNReal.ofReal p) volume := MemLp.indicator (f := g) (p := ENNReal.ofReal p) (μ := volume) hS hg
  let d (j : ℕ) := (s j).indicator H - B.indicator H
  have hd (j : ℕ) : MemLp (d j) (ENNReal.ofReal p) volume := (hi hG.mem (hs j)).sub (hi hG.mem hB)
  have herr : Tendsto (fun j => lpNorm (d j) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
    apply dominated_lp_zero (zero_lt_one.trans_le hp) (fun j => (hd j).1) hG.mem (C := 2) (by norm_num)
    · intro j
      apply Eventually.of_forall
      intro x
      have h1 := norm_indicator_le_norm_self (s := s j) H x
      have h2 := norm_indicator_le_norm_self (s := B) H x
      exact (norm_sub_le ((s j).indicator H x) (B.indicator H x)).trans (by linarith)
    · filter_upwards [ht,hz] with x hx hz'
      apply tendsto_const_nhds.congr'
      rcases lt_trichotomy (u x) 0 with h | h | h
      · filter_upwards [hx.eventually_lt_const h] with j hj
        simp [d,s,B,h.not_gt,hj.not_gt]
      · apply Eventually.of_forall; intro j
        by_cases hj : 0 < f j x <;> simp [d,s,B,h,hz' h,hj]
      · filter_upwards [hx.eventually_const_lt h] with j hj
        simp [d,s,B,h,hj]
  refine ⟨fun j => hi (hG.seq_mem j) (hs j),hi hG.mem hB,?_⟩
  apply squeeze_zero (fun _ => lpNorm_nonneg) _ (by simpa using hG.lim.add herr)
  intro j
  have he : (s j).indicator (G j)-B.indicator H=(s j).indicator (G j-H)+d j := by
    funext x
    by_cases h : x∈s j <;> simp [d,h]
  change lpNorm ((s j).indicator (G j)-B.indicator H) _ _ ≤ _
  rw [he]
  refine (lpNorm_add_le (hi ((hG.seq_mem j).sub hG.mem) (hs j)) (ENNReal.one_le_ofReal.mpr hp)).trans
    (add_le_add ?_ le_rfl)
  simpa only [one_mul] using norm_control zero_le_one ((hG.seq_mem j).sub hG.mem)
    ((hi ((hG.seq_mem j).sub hG.mem) (hs j)).1) (.of_forall fun x => by
      simpa only [one_mul] using norm_indicator_le_norm_self (s := s j) (G j-H) x)

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Filter Function MeasureTheory Metric Topology

open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.MixedBoundaryTests

namespace BlaschkeLebesgue.ExchangeTests

private theorem fixedStrong {V : Type} [NormedAddCommGroup V] {p : ℝ} {v : Plane→V}
    (h : MemLp v (ENNReal.ofReal p) volume) : Strong p (fun _ => v) v := ⟨fun _ => h,h,by simp⟩

private theorem fixed_sub {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ} (hp : 1≤p)
    {a : ℕ→Plane→V} {u b : Plane→V} (h : Strong p a u) (hb : MemLp b (ENNReal.ofReal p) volume) :
    Strong p (fun i => b-a i) (b-u) := by
  have hn : Strong p (fun i => -a i) (-u) :=
    h.field (fun _ z => -z) zero_le_one (by simp) (fun _ x y => by rw [show -x- -y= -(x-y) by abel,norm_neg,one_mul])
      (fun _ hm => hm.neg)
  simpa only [←sub_eq_add_neg] using (fixedStrong hb).add hn hp

private theorem seq_sign {V : Type} [NormedAddCommGroup V] {p : ℝ} (hp : 1≤p)
    {G : ℕ→Plane→V} {H : Plane→V} (hg : Strong p G H)
    {a : ℕ→Plane→ℝ} {u : Plane→ℝ} (ha : Strong p a u) (hm : ∀ i, Measurable (a i))
    (hu : Measurable u) (hz : ∀ᵐ x, u x=0 → H x=0) :
    Strong p (fun i => {x | 0<a i x}.indicator (G i)) ({x | 0<u x}.indicator H) := by
  have hi {g : Plane→V} (h : MemLp g (ENNReal.ofReal p) volume) {v : Plane→ℝ} (hv : Measurable v) :
      MemLp ({x | 0<v x}.indicator g) (ENNReal.ofReal p) volume :=
    MemLp.indicator (f := g) (p := ENNReal.ofReal p) (μ := volume) (measurableSet_lt measurable_const hv) h
  refine ⟨fun i => hi (hg.seq_mem i) (hm i),hi hg.mem hu,?_⟩
  apply tendsto_of_subseq_tendsto
  intro σ hσ
  have hA : Strong p (fun i => a (σ i)) u := ⟨fun i => ha.seq_mem _,ha.mem,ha.lim.comp hσ⟩
  have hG : Strong p (fun i => G (σ i)) H := ⟨fun i => hg.seq_mem _,hg.mem,hg.lim.comp hσ⟩
  obtain ⟨τ,hτ,ht⟩ := SymmetricMinimizers.exists_ae_subseq (zero_lt_one.trans_le hp) hA.seq_mem hA.mem hA.lim
  exact ⟨τ,(strong_sign_cut hp (hG.subseq hτ) (fun i => hm _) hu ht hz).lim⟩

private theorem scalar_cut {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ} (hp : 1≤p)
    {χ : Plane→ℝ} (hc : Measurable χ) (hb : ∀ x, χ x∈Icc 0 1)
    {f : ℕ→Plane→V} {v : Plane→V} (h : Strong p f v) :
    Strong p (fun i x => χ x • f i x) (fun x => χ x • v x) :=
  h.weight hp (a := fun _ => χ) (b := χ) (fun _ => hc.aestronglyMeasurable) hc.aestronglyMeasurable zero_le_one
    (fun _ x => by rw [Real.norm_of_nonneg (hb x).1]; exact (hb x).2)
    (fun x => by rw [Real.norm_of_nonneg (hb x).1]; exact (hb x).2) (.of_forall fun _ => tendsto_const_nhds)

private theorem scalar_field {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ}
    (A : Plane→V) (hc : Continuous A) {C : ℝ} (hb : ∀ x, ‖A x‖≤C)
    {f : ℕ→Plane→ℝ} {v : Plane→ℝ} (h : Strong p f v) :
    Strong p (fun i x => f i x • A x) (fun x => v x • A x) := by
  apply h.field (fun x t => t • A x) ((norm_nonneg _).trans (hb 0)) (by simp)
  · intro x t s
    rw [←sub_smul,norm_smul,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)
  · exact fun _ hm => hm.smul hc.aestronglyMeasurable

private theorem change_limit {V : Type} [NormedAddCommGroup V] {p : ℝ} {f : ℕ→Plane→V} {u v : Plane→V}
    (h : Strong p f u) (he : u=ᵐ[volume]v) : Strong p f v := by
  have hm := h.mem.ae_eq he
  refine ⟨h.seq_mem,hm,h.lim.congr fun i => ?_⟩
  rw [←toReal_eLpNorm ((h.seq_mem i).sub h.mem).1,←toReal_eLpNorm ((h.seq_mem i).sub hm).1]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae ((EventuallyEq.rfl (f := f i)).sub he))

theorem amount_vanishes {χ u b : Plane→ℝ} {G B : Plane→Plane→L[ℝ]ℝ}
    (hb : ∀ x, χ x∈Icc 0 1) (hord : ∀ᵐ x, χ x≠0 → b x≤u x) :
    ∀ᵐ x, amount χ u b x=0 ∧ amountG χ u b G B x=0 := by
  filter_upwards [hord] with x hx
  by_cases h0 : χ x=0
  · have hd : fderiv ℝ χ x=0 := IsLocalMin.fderiv_eq_zero (.of_forall fun t => h0 ▸ (hb t).1)
    simp [amount,amountG,h0,hd]
  · have hn := sub_nonpos.mpr (hx h0)
    simp only [amount,amountG,max_eq_left hn,mul_zero,zero_smul,add_zero,
      indicator_of_notMem (show x∉{y | 0<b y-u y} from hn.not_gt),smul_zero,and_self]

theorem upper_strong {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1≤p)
    {a : ℕ→Plane→ℝ} {A : ℕ→Plane→Plane→L[ℝ]ℝ} {u b : Plane→ℝ} {G B : Plane→Plane→L[ℝ]ℝ}
    (ha : Strong p a u) (hA : Strong p A G) (hm : ∀ i, Measurable (a i)) (hu : Measurable u) (hb : Measurable b)
    (hzu : ZeroTraceTrial K p u G) (hzb : ZeroTraceTrial K p b B)
    {χ : Plane→ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hχb : ∀ x, χ x∈Icc 0 1)
    (hord : ∀ᵐ x, χ x≠0 → b x≤u x) :
    Strong p (fun i => a i+amount χ (a i) b) u ∧
      Strong p (fun i => A i+amountG χ (a i) b (A i) B) G := by
  have hs := fixed_sub hp ha hzb.1
  have hS := fixed_sub hp hA hzb.2.1
  have hgrad := seq_sign hp hS hs (fun i => hb.sub (hm i)) (hb.sub hu)
    ((hzb.sub hK hp hzu).zero_level hK hp (hb.sub hu))
  have hpos := hs.lipschitz (LipschitzWith.id.const_max (0:ℝ)) (by simp)
  have hcval := scalar_cut hp hχ.continuous.measurable hχb hpos
  have hcgrad := scalar_cut hp hχ.continuous.measurable hχb hgrad
  have hd := hχ.continuous_fderiv (by simp)
  obtain ⟨C,hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous hd
  have hcg := scalar_field _ hd hC hpos
  have hsum := hcgrad.add hcg hp
  have h0 := amount_vanishes (G := G) (B := B) hχb hord
  have hva : Strong p (fun i => a i+amount χ (a i) b) (u+amount χ u b) := ha.add hcval hp
  have hga : Strong p (fun i => A i+amountG χ (a i) b (A i) B) (G+amountG χ u b G B) := hA.add hsum hp
  exact ⟨change_limit hva (h0.mono fun x hx => by simp [hx.1]),change_limit hga (h0.mono fun x hx => by simp [hx.2])⟩

theorem upper_strong_domains {K L : Set Plane} (hK : IsCompact K) (hL : IsCompact L) {p : ℝ} (hp : 1≤p)
    {a : ℕ→Plane→ℝ} {A : ℕ→Plane→Plane→L[ℝ]ℝ} {u b : Plane→ℝ} {G B : Plane→Plane→L[ℝ]ℝ}
    (ha : Strong p a u) (hA : Strong p A G) (hm : ∀ i, Measurable (a i)) (hu : Measurable u) (hb : Measurable b)
    (hzu : ZeroTraceTrial K p u G) (hzb : ZeroTraceTrial L p b B)
    {χ : Plane→ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hχb : ∀ x, χ x∈Icc 0 1)
    (hord : ∀ᵐ x, χ x≠0 → b x≤u x) :
    Strong p (fun i => a i+amount χ (a i) b) u ∧
      Strong p (fun i => A i+amountG χ (a i) b (A i) B) G := by
  have lift {U V : Set Plane} (hU : U⊆V) {w : Plane→ℝ} {H : Plane→Plane→L[ℝ]ℝ}
      (hz : ZeroTraceTrial U p w H) : ZeroTraceTrial V p w H := by
    obtain ⟨hw,hH,f,hf,h1,h2⟩ := hz
    exact ⟨hw,hH,f,fun i => ⟨(hf i).1,(hf i).2.trans (interior_mono hU)⟩,h1,h2⟩
  exact upper_strong (hK.union hL) hp ha hA hm hu hb (lift subset_union_left hzu)
    (lift subset_union_right hzb) hχ hc hχb hord

end BlaschkeLebesgue.ExchangeTests

end

section

open Set Filter MeasureTheory Function Asymptotics Metric

open scoped Topology ENNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244 BlaschkeLebesgue.GroundStateConvexity

namespace BlaschkeLebesgue.ShapeVariation

theorem moving_secant {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {A : E →L[ℝ] ℝ} {z v : E} (hF : HasStrictFDerivAt F A z)
    (t : ℕ → ℝ) (ht : ∀ j, 0 < t j) (x y : ℕ → E)
    (hx : Tendsto x atTop (𝓝 z)) (hy : Tendsto y atTop (𝓝 z))
    (hv : Tendsto (fun j => (t j)⁻¹ • (x j-y j)) atTop (𝓝 v)) :
    Tendsto (fun j => (F (x j)-F (y j))/t j) atTop (𝓝 (A v)) := by
  have ho := hF.isLittleO.comp_tendsto (hx.prodMk_nhds hy)
  have hb : (fun j => x j-y j) =O[atTop] t := by
    apply isBigO_iff.mpr
    refine ⟨‖v‖+1,?_⟩
    filter_upwards [hv.norm.eventually_lt_const (show ‖v‖ < ‖v‖+1 by linarith)] with j hj
    change ‖(t j)⁻¹ • (x j-y j)‖ < _ at hj
    rw [norm_smul_of_nonneg (inv_nonneg.mpr (ht j).le),←div_eq_inv_mul,div_lt_iff₀ (ht j)] at hj
    simpa only [Real.norm_of_nonneg (ht j).le] using hj.le
  have hrem := (ho.trans_isBigO hb).tendsto_div_nhds_zero
  have ha := (A.continuous.tendsto v).comp hv
  have h := hrem.add ha
  rw [zero_add] at h
  exact h.congr fun j => by
    change (F (x j)-F (y j)-A (x j-y j))/t j+A ((t j)⁻¹ • (x j-y j)) = _
    rw [map_smul,smul_eq_mul]
    ring

theorem energy_moving_secant {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ} (hp : 1 < p) (t : ℕ → ℝ) (ht : ∀ j, 0<t j)
    {x y : ℕ → E} {z v : E} (hx : Tendsto x atTop (𝓝 z)) (hy : Tendsto y atTop (𝓝 z))
    (hv : Tendsto (fun j => (t j)⁻¹ • (x j-y j)) atTop (𝓝 v))
    {J : ℕ → ℝ} {d : ℝ} (hJ : Tendsto (fun j => (J j-1)/t j) atTop (𝓝 d)) :
    Tendsto (fun j => (J j*‖x j‖^p-‖y j‖^p)/t j) atTop
      (𝓝 (d*‖z‖^p+p*‖z‖^(p-2)*⟪z,v⟫)) := by
  have h := moving_secant ((contDiff_norm_rpow (E := E) hp).hasStrictFDerivAt one_ne_zero) t ht x y hx hy hv
  have hval := hx.norm.rpow_const (p := p) (Or.inr (zero_lt_one.trans hp).le)
  have hsum := (hJ.mul hval).add h
  simpa only [fderiv_norm_rpow z hp,smul_apply,innerSL_apply_apply,smul_eq_mul] using
    (hsum.congr fun j => (show (J j-1)/t j*‖x j‖^p+(‖x j‖^p-‖y j‖^p)/t j =
      (J j*‖x j‖^p-‖y j‖^p)/t j by ring))

private theorem sum_power_bound {E : Type} [NormedAddCommGroup E] {p : ℝ} (hp : 0 < p) (x y : E) :
    ‖x‖^p ≤ (2:ℝ)^p*(‖y‖^p+‖x-y‖^p) := by
  let R := max ‖y‖ ‖x-y‖
  have hR : 0 ≤ R := (norm_nonneg y).trans (le_max_left ..)
  have hxy : ‖x‖ ≤ 2*R := by
    have h := norm_add_le y (x-y)
    rw [add_sub_cancel] at h
    linarith [le_max_left ‖y‖ ‖x-y‖,le_max_right ‖y‖ ‖x-y‖]
  apply (Real.rpow_le_rpow (norm_nonneg _) hxy hp.le).trans
  rw [Real.mul_rpow (by norm_num) hR]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total ‖y‖ ‖x-y‖ with h | h
  · simp only [R,max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
  · simp only [R,max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)

theorem moving_integral {E : Type} [NormedAddCommGroup E] {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    (G : ℕ → Plane → E) (U : Plane → E) (hm : ∀ j, MemLp (G j) (ENNReal.ofReal p) volume)
    (hu : MemLp U (ENNReal.ofReal p) volume)
    (hlim : Tendsto (fun j => lpNorm (G j-U) (ENNReal.ofReal p) volume) atTop (𝓝 0))
    (b : ℕ → Plane → ℝ) (f : Plane → ℝ) (hb : ∀ j, AEStronglyMeasurable (b j) volume)
    (hbnd : ∀ j, ∀ᵐ x, ‖b j x‖ ≤ C*‖G j x‖^p)
    (hfnd : ∀ᵐ x, ‖f x‖ ≤ C*‖U x‖^p) (ht : ∀ᵐ x, Tendsto (fun j => b j x) atTop (𝓝 (f x))) :
    Tendsto (fun j => ∫ x, b j x) atTop (𝓝 (∫ x, f x)) := by
  let A := C*(2:ℝ)^p
  have hA : 0 ≤ A := mul_nonneg hC (by positivity)
  have hCA : C ≤ A := le_mul_of_one_le_right hC (Real.one_le_rpow (by norm_num) hp.le)
  let w (x : Plane) := A*‖U x‖^p
  have hw : Integrable w := (energy_integrable hp hu).const_mul A
  have hw0 (x : Plane) : 0 ≤ w x := mul_nonneg hA (Real.rpow_nonneg (norm_nonneg _) _)
  let g (j : ℕ) (x : Plane) := max (-(w x)) (min (w x) (b j x))
  have hgm (j : ℕ) : AEStronglyMeasurable (g j) volume := continuous_max.comp_aestronglyMeasurable (hw.1.neg.prodMk (continuous_min.comp_aestronglyMeasurable (hw.1.prodMk (hb j))))
  have hgb (j : ℕ) (x : Plane) : ‖g j x‖ ≤ w x := by
    rw [Real.norm_eq_abs,abs_le]; dsimp [g]
    exact ⟨le_max_left ..,max_le (by linarith [hw0 x]) (min_le_left ..)⟩
  have hg (j : ℕ) : Integrable (g j) := hw.mono' (hgm j) (.of_forall (hgb j))
  have hgt := tendsto_integral_of_dominated_convergence w hgm hw (fun j => .of_forall (hgb j)) (f := f)
    (by filter_upwards [ht,hfnd] with x hx hfx
        have hfx' : -(w x) ≤ f x ∧ f x ≤ w x := (abs_le.mp (hfx.trans (mul_le_mul_of_nonneg_right hCA (Real.rpow_nonneg (norm_nonneg _) _))))
        have hh := (tendsto_const_nhds (x := -(w x))).max ((tendsto_const_nhds (x := w x)).min hx)
        simpa only [min_eq_right hfx'.2,max_eq_right hfx'.1] using hh)
  have hbi (j : ℕ) : Integrable (b j) := ((energy_integrable hp (hm j)).const_mul C).mono' (hb j) (hbnd j)
  have hdiff (j : ℕ) : ‖(∫ x, b j x)-(∫ x, g j x)‖ ≤ A*energy p volume (G j-U) := by
    rw [←integral_sub (hbi j) (hg j)]
    apply (norm_integral_le_integral_norm _).trans
    rw [energy,←integral_const_mul]
    apply integral_mono_ae ((hbi j).sub (hg j)).norm ((energy_integrable hp ((hm j).sub hu)).const_mul A)
    filter_upwards [hbnd j] with x hx
    have h1 := mul_le_mul_of_nonneg_left (sum_power_bound hp (G j x) (U x)) hC
    have h2 : |b j x| ≤ w x+A*‖(G j-U) x‖^p := by
      exact (hx.trans h1).trans_eq (by dsimp [w,A]; ring)
    change ‖b j x-max (-(w x)) (min (w x) (b j x))‖ ≤ _
    rw [Real.norm_eq_abs,abs_le]
    have hx' := abs_le.mp h2
    have he : 0 ≤ A*‖(G j-U) x‖^p := mul_nonneg hA (Real.rpow_nonneg (norm_nonneg _) _)
    rcases le_total (b j x) (-(w x)) with h | h
    · rw [min_eq_right (by linarith [hw0 x]),max_eq_left h]; constructor <;> linarith
    · rcases le_total (b j x) (w x) with h' | h'
      · rw [min_eq_right h',max_eq_right h,sub_self]; exact ⟨by linarith,he⟩
      · rw [min_eq_left h',max_eq_right (by linarith [hw0 x])]; constructor <;> linarith
  have hen : Tendsto (fun j => A*energy p volume (G j-U)) atTop (𝓝 0) := by
    have h := (hlim.rpow_const (p := p) (Or.inr hp.le)).const_mul A
    simpa only [Real.zero_rpow hp.ne',mul_zero,lpNorm_power hp ((hm _).sub hu).1] using h
  exact hgt.congr_dist (by
    apply squeeze_zero (fun _ => dist_nonneg) _ hen
    intro j; rw [dist_comm,dist_eq_norm]; exact hdiff j)

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Filter MeasureTheory Metric

open scoped Topology ENNReal RealInnerProductSpace

open OMA.S_arxiv_2011_07244

namespace BlaschkeLebesgue.ShapeVariation

theorem energy_secant_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p C W t j : ℝ} (hp : 1 < p) (hC : 0 ≤ C) (hW : 0 ≤ W) (ht : 0 < t)
    {x y : E} (hx : ‖x‖ ≤ C*W) (hy : ‖y‖ ≤ C*W)
    (hd : ‖x-y‖ ≤ t*(C*W)) (hj : |j-1| ≤ t*C) :
    ‖(j*‖x‖^p-‖y‖^p)/t‖ ≤ ((C+p)*C^p)*W^p := by
  let R := C*W
  have hR : 0≤R := mul_nonneg hC hW
  have hp0 := zero_lt_one.trans hp
  have hdiff : ‖‖x‖^p-‖y‖^p‖ ≤ (p*R^(p-1))*‖x-y‖ := by
    apply Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := closedBall (0:E) R)
      (f := fun z : E => ‖z‖^p) (fun z _ => (contDiff_norm_rpow (E := E) hp).differentiable one_ne_zero z) _
      (convex_closedBall 0 R) (by simpa using hy) (by simpa using hx)
    intro z hz
    rw [norm_fderiv_norm_id_rpow z hp]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (by simpa using hz) (by linarith)) hp0.le
  have hRpow : R^(p-1)*R=R^p := by
    rw [←Real.rpow_add_one' hR (by linarith : p-1+1≠0),sub_add_cancel]
  have h1 : ‖(j-1)*‖x‖^p‖ ≤ (t*C)*R^p := by
    rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
    exact mul_le_mul hj (Real.rpow_le_rpow (norm_nonneg _) hx hp0.le) (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg ht.le hC)
  have h2 := hdiff.trans (mul_le_mul_of_nonneg_left hd (mul_nonneg hp0.le (Real.rpow_nonneg hR _)))
  rw [norm_div,Real.norm_of_nonneg ht.le,div_le_iff₀ ht]
  calc
    ‖j*‖x‖^p-‖y‖^p‖ = ‖(j-1)*‖x‖^p+(‖x‖^p-‖y‖^p)‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ (t*C)*R^p + (p*R^(p-1))*(t*R) := add_le_add h1 h2
    _ = _ := by calc
                  _ = t*C*R^p+p*t*(R^(p-1)*R) := by ring
                  _ = _ := by rw [hRpow]; dsimp [R]; rw [Real.mul_rpow hC hW]; ring

theorem energy_integral_moving_secant {p C : ℝ} (hp : 1<p) (hC : 0≤C)
    (t : ℕ → ℝ) (ht : ∀ i, 0<t i)
    (W : ℕ → Plane → Plane) (U : Plane → Plane)
    (hm : ∀ i, MemLp (W i) (ENNReal.ofReal p) volume) (hu : MemLp U (ENNReal.ofReal p) volume)
    (hstrong : Tendsto (fun i => lpNorm (W i-U) (ENNReal.ofReal p) volume) atTop (𝓝 0))
    (A : ℕ → Plane → Plane) (V : Plane → Plane) (J : ℕ → Plane → ℝ) (d : Plane → ℝ)
    (hAm : ∀ i, AEStronglyMeasurable (A i) volume) (hJm : ∀ i, AEStronglyMeasurable (J i) volume)
    (hU : ∀ᵐ x, Tendsto (fun i => W i x) atTop (𝓝 (U x)))
    (hA : ∀ᵐ x, Tendsto (fun i => A i x) atTop (𝓝 (U x)))
    (hV : ∀ᵐ x, Tendsto (fun i => (t i)⁻¹ • (A i x-W i x)) atTop (𝓝 (V x)))
    (hd : ∀ᵐ x, Tendsto (fun i => (J i x-1)/t i) atTop (𝓝 (d x)))
    (hb : ∀ i, ∀ᵐ x, ‖A i x‖≤C*‖W i x‖ ∧ ‖W i x‖≤C*‖W i x‖ ∧
      ‖A i x-W i x‖≤t i*(C*‖W i x‖) ∧ |J i x-1|≤t i*C) :
    Tendsto (fun i => ∫ x, (J i x*‖A i x‖^p-‖W i x‖^p)/t i) atTop
      (𝓝 (∫ x, d x*‖U x‖^p+p*‖U x‖^(p-2)*⟪U x,V x⟫)) := by
  have hp0 := zero_lt_one.trans hp
  let D := (C+p)*C^p
  have hD : 0 ≤ D := mul_nonneg (add_nonneg hC hp0.le) (Real.rpow_nonneg hC _)
  have hm' (i : ℕ) : AEStronglyMeasurable (fun x => (J i x*‖A i x‖^p-‖W i x‖^p)/t i) volume :=
    (show Continuous (fun z : ℝ => z / t i) by fun_prop).comp_aestronglyMeasurable (((hJm i).mul ((Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable (hAm i).norm)).sub
      ((Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable (hm i).1.norm))
  have hlim : ∀ᵐ x, Tendsto (fun i => (J i x*‖A i x‖^p-‖W i x‖^p)/t i) atTop
      (𝓝 (d x*‖U x‖^p+p*‖U x‖^(p-2)*⟪U x,V x⟫)) := by
    filter_upwards [hU,hA,hV,hd] with x hx ha hv hj
    exact energy_moving_secant hp t ht ha hx hv hj
  have hb' (i : ℕ) : ∀ᵐ x, ‖(J i x*‖A i x‖^p-‖W i x‖^p)/t i‖≤D*‖W i x‖^p :=
    (hb i).mono fun x hx => energy_secant_bound hp hC (norm_nonneg _) (ht i) hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
  apply moving_integral hp0 hD W U hm hu hstrong _ _ hm' hb' _ hlim
  filter_upwards [hlim,hU,ae_all_iff.mpr hb'] with x hx hu' hb'
  apply le_of_tendsto_of_tendsto' hx.norm (((hu'.norm.rpow_const (p := p) (Or.inr hp0.le)).const_mul D)) hb'

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Filter MeasureTheory Function

open scoped Topology ENNReal RealInnerProductSpace

open OMA.S_arxiv_2011_07244 BlaschkeLebesgue.MixedBoundaryTests

open BlaschkeLebesgue.GroundStateConvexity

namespace BlaschkeLebesgue.ShapeVariation

structure MaterialSequence (t : ℕ → ℝ) (T : ℕ → Deformation) (D : Plane → Plane →L[ℝ] Plane) (C : ℝ) : Prop where
  positive : ∀ i, 0<t i
  time_zero : Tendsto t atTop (𝓝 0)
  one_le : 1≤C
  jac_bound : ∀ i x, |(T i).jac x|≤C
  inverse_bound : ∀ i x, ‖(T i).inverseSpatial x‖≤C
  jac_change : ∀ i x, |(T i).jac x-1|≤t i*C
  inverse_change : ∀ i x, ‖(T i).inverseSpatial x-ContinuousLinearMap.id ℝ Plane‖≤t i*C
  jac_rate : ∀ x, Tendsto (fun i => ((T i).jac x-1)/t i) atTop (𝓝 (LinearMap.trace ℝ Plane (D x).toLinearMap))
  inverse_rate : ∀ x, Tendsto (fun i => (t i)⁻¹ • ((T i).inverseSpatial x-ContinuousLinearMap.id ℝ Plane))
    atTop (𝓝 (-D x))

namespace MaterialSequence

theorem subsequence {t T D C} (h : MaterialSequence t T D C) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    MaterialSequence (t ∘ n) (T ∘ n) D C :=
  ⟨fun i => h.positive (n i),h.time_zero.comp hn,h.one_le,fun i => h.jac_bound (n i),fun i => h.inverse_bound (n i),
    fun i => h.jac_change (n i),fun i => h.inverse_change (n i),fun x => (h.jac_rate x).comp hn,fun x => (h.inverse_rate x).comp hn⟩

theorem inverse_tendsto {t T D C} (h : MaterialSequence t T D C) (x : Plane) :
    Tendsto (fun i => (T i).inverseSpatial x) atTop (𝓝 (ContinuousLinearMap.id ℝ Plane)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun i => h.inverse_change i x)
    (by simpa using h.time_zero.mul_const C)

end MaterialSequence

private theorem material_sub_div (g : Plane →L[ℝ] ℝ) (b : Plane →L[ℝ] Plane) (s : ℝ) :
    s⁻¹ • (materialVector g b-(InnerProductSpace.toDual ℝ Plane).symm g) =
    materialVector g (s⁻¹ • (b-ContinuousLinearMap.id ℝ Plane)) := by
  rw [materialVector,materialVector,←map_sub,←map_smul]
  congr 1
  ext x
  simp

private theorem material_norm_change (g : Plane →L[ℝ] ℝ) (b : Plane →L[ℝ] Plane) :
    ‖materialVector g b-(InnerProductSpace.toDual ℝ Plane).symm g‖ ≤
      ‖b-ContinuousLinearMap.id ℝ Plane‖*‖g‖ := by
  have eqn := material_sub_div g b 1
  simp only [inv_one,one_smul] at eqn
  rw [eqn]
  exact materialVector_bound _ _

private theorem material_neg_contraction (g : Plane →L[ℝ] ℝ) (d : Plane →L[ℝ] Plane) :
    ⟪(InnerProductSpace.toDual ℝ Plane).symm g,materialVector g (-d)⟫ =
      -g (d ((InnerProductSpace.toDual ℝ Plane).symm g)) := by
  rw [real_inner_comm,materialVector,InnerProductSpace.toDual_symm_apply]; simp

set_option maxHeartbeats 1000000 in
theorem moving_gradient_integral {p C : ℝ} (hp : 1<p) {t T D} (ht : MaterialSequence t T D C)
    {G : ℕ → Plane → Plane →L[ℝ] ℝ} {g : Plane → Plane →L[ℝ] ℝ} (hG : Strong p G g)
    (hae : ∀ᵐ x, Tendsto (fun i => G i x) atTop (𝓝 (g x))) :
    Tendsto (fun i => ∫ x, ((T i).jac x*‖(G i x).comp ((T i).inverseSpatial x)‖^p-‖G i x‖^p)/t i) atTop
      (𝓝 (∫ x, LinearMap.trace ℝ Plane (D x).toLinearMap*‖g x‖^p-p*‖g x‖^(p-2)*
        (g x (D x ((InnerProductSpace.toDual ℝ Plane).symm (g x)))))) := by
  let R := (InnerProductSpace.toDual ℝ Plane).symm
  let W (i : ℕ) := R ∘ G i
  let U := R ∘ g
  let A (i : ℕ) (x : Plane) := materialVector (G i x) ((T i).inverseSpatial x)
  let V (x : Plane) := materialVector (g x) (-D x)
  have hW : Strong p W U := hG.comp R.toContinuousLinearEquiv.toContinuousLinearMap
  have hAcont : Continuous (fun z : (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] Plane) => materialVector z.1 z.2) :=
    R.continuous.comp (continuous_fst.clm_comp continuous_snd)
  have haM (i : ℕ) : AEStronglyMeasurable (A i) volume := hAcont.comp_aestronglyMeasurable
    ((hG.seq_mem i).1.prodMk (((measurable_fderiv ℝ ((T i).map.symm : Plane → Plane)).comp (T i).map.continuous.measurable).aestronglyMeasurable))
  have hww : ∀ᵐ x, Tendsto (fun i => W i x) atTop (𝓝 (U x)) :=
    hae.mono fun x hx => (R.continuous.tendsto _).comp hx
  have hA : ∀ᵐ x, Tendsto (fun i => A i x) atTop (𝓝 (U x)) := by
    filter_upwards [hae] with x hx
    have h := (hAcont.tendsto _).comp (hx.prodMk_nhds (ht.inverse_tendsto x))
    change Tendsto (fun i => A i x) _ (𝓝 (materialVector (g x) (ContinuousLinearMap.id ℝ Plane))) at h
    simpa only [materialVector,ContinuousLinearMap.comp_id,U,R,comp_apply] using h
  have hV : ∀ᵐ x, Tendsto (fun i => (t i)⁻¹ • (A i x-W i x)) atTop (𝓝 (V x)) := by
    filter_upwards [hae] with x hx
    have hh := (hAcont.tendsto _).comp (hx.prodMk_nhds (ht.inverse_rate x))
    apply hh.congr
    intro i
    exact (material_sub_div (G i x) ((T i).inverseSpatial x) (t i)).symm
  have hC := zero_le_one.trans ht.one_le
  have hb (i : ℕ) (x : Plane) : ‖A i x‖≤C*‖W i x‖ ∧ ‖W i x‖≤C*‖W i x‖ ∧
      ‖A i x-W i x‖≤t i*(C*‖W i x‖) ∧ |(T i).jac x-1|≤t i*C := by
    have hnorm : ‖W i x‖=‖G i x‖ := R.norm_map _
    rw [hnorm]
    exact ⟨(materialVector_bound _ _).trans (mul_le_mul_of_nonneg_right (ht.inverse_bound i x) (norm_nonneg _)),
      le_mul_of_one_le_left (norm_nonneg _) ht.one_le,(material_norm_change _ _).trans
        (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (ht.inverse_change i x) (norm_nonneg _)),ht.jac_change i x⟩
  have h := energy_integral_moving_secant hp hC t ht.positive W U hW.seq_mem hW.mem hW.lim A V
    (fun i => (T i).jac) _ haM (fun i => (T i).measurable_jac.aestronglyMeasurable) hww hA hV
    (.of_forall ht.jac_rate) (fun i => .of_forall (hb i))
  have hAn (i : ℕ) (x : Plane) : ‖A i x‖=‖(G i x).comp ((T i).inverseSpatial x)‖ := R.norm_map _
  have hWn (i : ℕ) (x : Plane) : ‖W i x‖=‖G i x‖ := R.norm_map _
  have hUn (x : Plane) : ‖U x‖=‖g x‖ := R.norm_map _
  have hUV (x : Plane) : ⟪U x,V x⟫ = - g x (D x (R (g x))) := material_neg_contraction _ _
  simpa only [hAn,hWn,hUn,hUV,mul_neg,←sub_eq_add_neg,R] using h

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Filter MeasureTheory Function

open scoped Topology ENNReal RealInnerProductSpace

open OMA.S_arxiv_2011_07244 BlaschkeLebesgue.MixedBoundaryTests

open BlaschkeLebesgue.GroundStateConvexity

namespace BlaschkeLebesgue.ShapeVariation

theorem moving_mass_integral {p C : ℝ} (hp : 1<p) {t T D} (hs : MaterialSequence t T D C)
    {v : ℕ → Plane → ℝ} {u : Plane → ℝ} (hv : Strong p v u)
    (hae : ∀ᵐ x, Tendsto (fun i => v i x) atTop (𝓝 (u x))) :
    Tendsto (fun i => ∫ x, (((T i).jac x-1)/t i)*|v i x|^p) atTop
      (𝓝 (∫ x, LinearMap.trace ℝ Plane (D x).toLinearMap*|u x|^p)) := by
  have hp0 := zero_lt_one.trans hp
  have hC := zero_le_one.trans hs.one_le
  have hm (i : ℕ) : AEStronglyMeasurable (fun x => (((T i).jac x-1)/t i)*|v i x|^p) volume :=
    (((show Continuous (fun z : ℝ => (z-1)/t i) by fun_prop).comp_aestronglyMeasurable
      (T i).measurable_jac.aestronglyMeasurable).mul
      ((Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable (hv.seq_mem i).1.norm))
  have hb (i : ℕ) (x : Plane) : ‖(((T i).jac x-1)/t i)*|v i x|^p‖ ≤ C*‖v i x‖^p := by
    rw [norm_mul,norm_div,Real.norm_of_nonneg (hs.positive i).le,Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (hs.positive i)).mpr ((hs.jac_change i x).trans_eq (mul_comm ..)))
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hl : ∀ᵐ x, Tendsto (fun i => (((T i).jac x-1)/t i)*|v i x|^p) atTop
      (𝓝 (LinearMap.trace ℝ Plane (D x).toLinearMap*|u x|^p)) :=
    hae.mono fun x hx => (hs.jac_rate x).mul (hx.abs.rpow_const (Or.inr hp0.le))
  apply moving_integral hp0 hC v u hv.seq_mem hv.mem hv.lim _ _ hm (fun i => .of_forall (hb i)) _ hl
  filter_upwards [hl,hae] with x hx hu
  exact le_of_tendsto_of_tendsto' hx.norm ((hu.norm.rpow_const (Or.inr hp0.le)).const_mul C) (fun i => hb i x)

theorem weighted_energy_integrable {E : Type} [NormedAddCommGroup E] {p C : ℝ} (hp : 0<p)
    {G : Plane → E} (hg : MemLp G (ENNReal.ofReal p) volume) {J : Plane → ℝ}
    (hJ : Measurable J) (hb : ∀ x, |J x|≤C) : Integrable (fun x => J x*‖G x‖^p) := by
  have h := energy_integrable hp hg
  exact (h.const_mul C).mono' (hJ.aestronglyMeasurable.mul h.1)
    (.of_forall fun x => by rw [norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
                            exact mul_le_mul_of_nonneg_right (hb x) (Real.rpow_nonneg (norm_nonneg _) _))

theorem material_covector_mem {p C : ℝ} (T : Deformation) (hb : ∀ x, ‖T.inverseSpatial x‖≤C)
    {G : Plane → Plane →L[ℝ] ℝ} (hg : MemLp G (ENNReal.ofReal p) volume) :
    MemLp (fun x => (G x).comp (T.inverseSpatial x)) (ENNReal.ofReal p) volume := by
  have hm := (measurable_fderiv ℝ (T.map.symm : Plane → Plane)).comp T.map.continuous.measurable
  exact hg.of_le_mul ((continuous_fst.clm_comp continuous_snd).comp_aestronglyMeasurable (hg.1.prodMk hm.aestronglyMeasurable))
    (.of_forall fun x => ((G x).opNorm_comp_le _).trans (by rw [mul_comm C]; exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)))

theorem moving_stress_limit {p C : ℝ} (hp : 1<p) {t T D} (hs : MaterialSequence t T D C) (lam : ℝ)
    {v : ℕ → Plane → ℝ} {u : Plane → ℝ} (hv : Strong p v u)
    {H : ℕ → Plane → Plane →L[ℝ] ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hG : Strong p H G) :
    Tendsto (fun i => ((T i).materialEnergy p lam (v i) (H i)-signedEnergy p lam (v i) (H i))/t i) atTop
      (𝓝 (stressWork p lam u G D)) := by
  have hp0 := zero_lt_one.trans hp
  refine Filter.tendsto_of_subseq_tendsto fun n hn => ?_
  have hPair := hv.pair hG hp.le
  obtain ⟨s,hmono,hae⟩ := BlaschkeLebesgue.SymmetricMinimizers.exists_ae_subseq hp0
    (fun i => hPair.seq_mem (n i)) hPair.mem (hPair.lim.comp hn)
  let k := n ∘ s
  have hk : Tendsto k atTop atTop := hn.comp hmono.tendsto_atTop
  have hg' : Strong p (H ∘ k) G := ⟨fun i => hG.seq_mem _,hG.mem,hG.lim.comp hk⟩
  have hv' : Strong p (v ∘ k) u := ⟨fun i => hv.seq_mem _,hv.mem,hv.lim.comp hk⟩
  have hEae : ∀ᵐ x, Tendsto (fun i => H (k i) x) atTop (𝓝 (G x)) := by
    filter_upwards [hae] with x hx
    exact (continuous_snd.tendsto (u x,G x)).comp hx
  have hMae : ∀ᵐ x, Tendsto (fun i => v (k i) x) atTop (𝓝 (u x)) := by
    filter_upwards [hae] with x hx
    exact (continuous_fst.tendsto (u x,G x)).comp hx
  have hE := moving_gradient_integral hp (hs.subsequence hk) hg' hEae
  have hM := moving_mass_integral hp (hs.subsequence hk) hv' hMae
  refine ⟨s,(hE.sub (hM.const_mul lam)).congr (fun i => ?_)⟩
  let m := k i
  have hN := weighted_energy_integrable hp0 (material_covector_mem (T m) (hs.inverse_bound m) (hG.seq_mem m))
    (T m).measurable_jac (hs.jac_bound m)
  have hn' := energy_integrable hp0 (hG.seq_mem m)
  have hD := weighted_energy_integrable hp0 (hv.seq_mem m) (T m).measurable_jac (hs.jac_bound m)
  have hd' := energy_integrable hp0 (hv.seq_mem m)
  change (∫ x, ((T m).jac x*‖(H m x).comp ((T m).inverseSpatial x)‖^p-‖H m x‖^p)/t m)-
    lam*(∫ x, (((T m).jac x-1)/t m)*|v m x|^p) = ((T m).materialEnergy p lam (v m) (H m)-signedEnergy p lam (v m) (H m))/t m
  simp only [Real.norm_eq_abs] at hD hd'
  have heq (x : Plane) : (((T m).jac x-1)/t m)*|v m x|^p=((T m).jac x*|v m x|^p-|v m x|^p)/t m := by ring
  simp only [heq,integral_div,integral_sub hN hn',integral_sub hD hd',Deformation.materialEnergy,signedEnergy]
  ring

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Function Filter MeasureTheory Topology

open scoped ENNReal NNReal ContDiff

open OMA.S_arxiv_2011_07244 BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.MixedBoundaryTests

namespace BlaschkeLebesgue.AmbientCoefficients.SmoothMotion

def Realizes (F : SmoothMotion) (t : ℝ) (T : Deformation) : Prop :=
  (T.map : Plane→Plane)=(fun x => F.map (t,x)) ∧ T.regular=univ

structure Sequence (F : SmoothMotion) (t : ℕ→ℝ) (T : ℕ→Deformation) (C : ℝ) : Prop where
  realizes : ∀ i, F.Realizes (t i) (T i)
  material : MaterialSequence t T (fderiv ℝ F.initialVelocity) C
  forward_bound : ∀ i x, ‖fderiv ℝ (T i).map x‖≤C
  backward_bound : ∀ i x, ‖fderiv ℝ (T i).map.symm x‖≤C
  backward_det_bound : ∀ i x, |(fderiv ℝ (T i).map.symm x).det|≤C
  forward_change : ∀ i x, ‖fderiv ℝ (T i).map x-ContinuousLinearMap.id ℝ Plane‖≤t i*C

namespace Sequence

variable {F : SmoothMotion} {t : ℕ→ℝ} {T : ℕ→Deformation} {C : ℝ} (S : Sequence F t T C)

include S

theorem map_smooth (i : ℕ) : ContDiff ℝ 1 (T i).map := by
  have h := (T i).smoothOn
  rwa [(S.realizes i).2,contDiffOn_univ] at h

theorem symm_smooth (i : ℕ) : ContDiff ℝ 1 (T i).map.symm := by
  have h := (T i).inverseSmoothOn
  simpa only [(S.realizes i).2,Set.image_univ,(T i).map.surjective.range_eq,contDiffOn_univ] using h

theorem forward_det_bound (i : ℕ) (x : Plane) : |(fderiv ℝ (T i).map x).det|≤C := by
  simpa only [Deformation.jac,abs_abs] using S.material.jac_bound i x

theorem fixed (i : ℕ) {x : Plane} (hx : x∉F.compact) : (T i).map x=x :=
  (congrFun (S.realizes i).1 x).trans (F.fixed _ _ hx)

theorem map_tendsto (x : Plane) : Tendsto (fun i => (T i).map x) atTop (𝓝 x) := by
  have h := ((F.smooth.continuous.comp (continuous_id.prodMk (continuous_const (y := x)))).tendsto 0).comp S.material.time_zero
  change Tendsto (fun i => F.map (t i,x)) atTop (𝓝 (F.map (0,x))) at h
  simpa only [F.at_zero,fun i => congrFun (S.realizes i).1 x] using h

theorem derivative_tendsto (x : Plane) :
    Tendsto (fun i => fderiv ℝ (T i).map x) atTop (𝓝 (ContinuousLinearMap.id ℝ Plane)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun i => S.forward_change i x)
    (by simpa only [zero_mul] using S.material.time_zero.mul_const C)

theorem pullback_strong {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1≤p)
    {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ} (hz : ZeroTraceTrial K p u G) :
    Strong p (fun i => u ∘ (T i).map) u ∧
    Strong p (fun i => transportedField (T i).map.symm G) G := by
  apply hz.moving_transport hK hp (fun i => (T i).map.symm) (C := C) (zero_le_one.trans S.material.one_le)
    (fun i => map_inverse_le ((S.symm_smooth i).differentiable one_ne_zero) (S.backward_det_bound i)) S.map_tendsto
    _ S.forward_bound S.derivative_tendsto
  intro B hB
  refine ⟨F.compact ∪ B,F.isCompact.union hB,fun i x hx => ?_⟩
  by_cases h : x∈F.compact
  · exact Or.inl h
  · exact Or.inr (by change (T i).map x∈B at hx; rwa [S.fixed i h] at hx)

end Sequence

private def Step (c t : ℝ) (T : Deformation) : Prop :=
  ∀ x, ‖fderiv ℝ T.map x‖≤c ∧ ‖fderiv ℝ T.map.symm x‖≤c ∧ |(fderiv ℝ T.map.symm x).det|≤c ∧
    ‖fderiv ℝ T.map x-ContinuousLinearMap.id ℝ Plane‖≤t*c ∧
    |T.jac x|≤c ∧ ‖T.inverseSpatial x‖≤c ∧ |T.jac x-1|≤t*c ∧
    ‖T.inverseSpatial x-ContinuousLinearMap.id ℝ Plane‖≤t*c

private theorem step_eventual (F : SmoothMotion) : ∃ C : ℝ, 1≤C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
    ∀ T, F.Realizes t T → Step C t T := by
  obtain ⟨c,hc,h⟩ := F.realized_uniform
  refine ⟨c+1,by linarith,?_⟩
  filter_upwards [h.filter_mono (nhdsWithin_le_nhds (s := Ioi 0)),self_mem_nhdsWithin,
    (eventually_lt_nhds (zero_lt_one' ℝ)).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))] with t hT ht ht1
  intro T hreal x
  obtain ⟨_,_,hf,hb,hi,hj,hji⟩ := hT T hreal.1 hreal.2 x
  have ht0 : 0<t := ht
  simp only [abs_of_pos ht0,mul_comm c t] at hf hb hi hj hji
  have htc : t*c≤c := (mul_le_mul_of_nonneg_right ht1.le (zero_le_one.trans hc)).trans_eq (one_mul _)
  have hstep : t*c≤t*(c+1) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
  have hnorm (A : Plane→L[ℝ]Plane) (hA : ‖A-ContinuousLinearMap.id ℝ Plane‖≤t*c) : ‖A‖≤c+1 := by
    have h := norm_le_norm_sub_add A (ContinuousLinearMap.id ℝ Plane)
    rw [ContinuousLinearMap.norm_id] at h
    linarith only [h,hA,htc]
  have habs (a : ℝ) (hA : |a-1|≤t*c) : |a|≤c+1 := by
    have h := abs_sub_abs_le_abs_sub a 1
    rw [abs_one] at h
    linarith only [h,hA,htc]
  exact ⟨hnorm _ hf,hnorm _ hb,(by simpa only [abs_abs] using habs _ hji),hf.trans hstep,
    habs _ hj,hnorm _ hi,hj.trans hstep,hi.trans hstep⟩

private theorem sequence_of_step {F : SmoothMotion} {t : ℕ→ℝ} {T : ℕ→Deformation} {C : ℝ}
    (hC : 1≤C) (ht : ∀ i,0<t i) (ht0 : Tendsto t atTop (𝓝 0))
    (hreal : ∀ i, F.Realizes (t i) (T i)) (hs : ∀ i, Step C (t i) (T i)) : Sequence F t T C := by
  have hr := F.realized_rates t ht ht0 T (fun i => (hreal i).1) (fun i => (hreal i).2)
  refine ⟨hreal,⟨ht,ht0,hC,fun i x => (hs i x).2.2.2.2.1,fun i x => (hs i x).2.2.2.2.2.1,
    fun i x => (hs i x).2.2.2.2.2.2.1,fun i x => (hs i x).2.2.2.2.2.2.2,
    fun x => (hr x).2,fun x => (hr x).1⟩,fun i x => (hs i x).1,fun i x => (hs i x).2.1,
    fun i x => (hs i x).2.2.1,fun i x => (hs i x).2.2.2.1⟩

theorem exists_sequence (F : SmoothMotion) {P : ℝ→Deformation→Prop}
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ T, F.Realizes t T ∧ P t T) :
    ∃ (t : ℕ→ℝ) (T : ℕ→Deformation) (C : ℝ), Sequence F t T C ∧ ∀ i, P (t i) (T i) := by
  obtain ⟨C,hC,hs⟩ := step_eventual F
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t ∧ ∃ T, F.Realizes t T ∧ Step C t T ∧ P t T := by
    filter_upwards [self_mem_nhdsWithin,hs,h] with t ht hstep hT
    obtain ⟨T,hr,hp⟩ := hT
    exact ⟨ht,T,hr,hstep T hr,hp⟩
  obtain ⟨t,hlim,hall⟩ := exists_seq_forall_of_frequently he.frequently
  choose T hR hS hP using fun i => (hall i).2
  exact ⟨t,T,C,sequence_of_step hC (fun i => (hall i).1) (hlim.mono_right nhdsWithin_le_nhds) hR hS,hP⟩

end BlaschkeLebesgue.AmbientCoefficients.SmoothMotion

end

section

open Set Metric Filter MeasureTheory OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.Caps BlaschkeLebesgue.CircularSectors BlaschkeLebesgue.CircularHexagons

open BlaschkeLebesgue.HexagonCoefficients BlaschkeLebesgue.ShapeVariation

open BlaschkeLebesgue.AmbientMotion BlaschkeLebesgue.LocalDiskWork

open scoped Topology ContDiff

namespace BlaschkeLebesgue.TangentDiskMotion

noncomputable def tangentPart (c : Plane) (V : Plane → Plane) (x : Plane) :=
  V x - ((inner ℝ (V x) (x-c))/‖x-c‖^2) • (x-c)

theorem tangentPart_orthogonal (c : Plane) (V : Plane → Plane) (x : Plane) :
    inner ℝ (tangentPart c V x) (x-c)=0 := by
  by_cases h : x=c
  · simp [h]
  have hn : ‖x-c‖≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  rw [tangentPart,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,div_mul_cancel₀ _ (pow_ne_zero 2 hn),sub_self]

theorem tangentPart_support (c : Plane) (V : Plane → Plane) :
    Function.support (tangentPart c V) ⊆ Function.support V := by
  intro x hx
  by_contra hy
  have hz : V x=0 := Function.notMem_support.mp hy
  exact hx (by simp [tangentPart,hz])

theorem tangentPart_smooth (c : Plane) {V : Plane → Plane} (hV : ContDiff ℝ ∞ V) (hc : c ∉ tsupport V) :
    ContDiff ℝ ∞ (tangentPart c V) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x=c
  · subst x
    apply (contDiffAt_const (c:=(0:Plane))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport V).isOpen_compl.mem_nhds hc] with y hy
    simp [tangentPart,image_eq_zero_of_notMem_tsupport hy]
  · have hn : ‖x-c‖≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
    have hsq : ContDiffAt ℝ ∞ (fun y : Plane => ‖y-c‖^2) x :=
      ((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffAt
    unfold tangentPart
    exact hV.contDiffAt.sub (((hV.contDiffAt.inner ℝ (contDiffAt_id.sub contDiffAt_const)).div hsq
      (pow_ne_zero 2 hn)).smul (contDiffAt_id.sub contDiffAt_const))

noncomputable def tangentMotion (c : Plane) (Y : Plane → Plane) (p : ℝ × Plane) : Plane :=
  c+(‖p.2-c‖/Real.sqrt (‖p.2-c‖^2+p.1^2*‖Y p.2‖^2)) • ((p.2-c)+p.1 • Y p.2)

private theorem motion_zero_field (c : Plane) (Y : Plane → Plane) (t : ℝ) {x : Plane}
    (hx : Y x=0) : tangentMotion c Y (t,x)=x := by
  by_cases he : x=c
  · simp [tangentMotion,he]
  · have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr he)
    simp [tangentMotion,hx,Real.sqrt_sq (norm_nonneg _),hn,add_comm c]

theorem tangentMotion_zero (c : Plane) (Y : Plane → Plane) (x : Plane) : tangentMotion c Y (0,x)=x := by
  by_cases he : x=c
  · simp [tangentMotion,he]
  · have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr he)
    simp [tangentMotion,Real.sqrt_sq (norm_nonneg _),hn,add_comm c]

theorem tangentMotion_smooth (c : Plane) {Y : Plane → Plane} (hY : ContDiff ℝ ∞ Y) (hc : c ∉ tsupport Y) :
    ContDiff ℝ ∞ (tangentMotion c Y) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases he : p.2=c
  · have hne : ∀ᶠ z : ℝ × Plane in 𝓝 p, z.2 ∉ tsupport Y := continuous_snd.continuousAt
      ((isClosed_tsupport Y).isOpen_compl.mem_nhds (he ▸ hc))
    exact contDiffAt_snd.congr_of_eventuallyEq (hne.mono fun z hz => motion_zero_field c Y z.1 (image_eq_zero_of_notMem_tsupport hz))
  · have hdiff : ContDiffAt ℝ ∞ (fun z : ℝ × Plane => z.2-c) p := contDiffAt_snd.sub contDiffAt_const
    have hF : ContDiffAt ℝ ∞ (fun z : ℝ × Plane => Y z.2) p := hY.contDiffAt.comp _ contDiffAt_snd
    have hn := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he))
    have hpos : 0< ‖p.2-c‖^2+p.1^2*‖Y p.2‖^2 := by positivity
    have hden := ((hdiff.norm_sq ℝ).add ((contDiffAt_fst.pow 2).mul (hF.norm_sq ℝ))).sqrt hpos.ne'
    exact contDiffAt_const.add (((hdiff.norm ℝ (sub_ne_zero.mpr he)).div hden
      (Real.sqrt_pos.mpr hpos).ne').smul (hdiff.add (contDiffAt_fst.smul hF)))

theorem tangentMotion_preserves_radius (c : Plane) (Y : Plane → Plane)
    (ho : ∀ x, inner ℝ (Y x) (x-c)=0) (t : ℝ) (x : Plane) :
    dist (tangentMotion c Y (t,x)) c=dist x c := by
  have hs : ‖(x-c)+t • Y x‖^2=‖x-c‖^2+t^2*‖Y x‖^2 := by
    rw [norm_add_sq_real,real_inner_smul_right,real_inner_comm (Y x) (x-c),ho,norm_smul,Real.norm_eq_abs]
    rw [mul_pow,sq_abs]; ring
  have he : Real.sqrt (‖x-c‖^2+t^2*‖Y x‖^2) = ‖(x-c)+t • Y x‖ := by rw [←hs,Real.sqrt_sq (norm_nonneg _)]
  rw [tangentMotion,dist_eq_norm,add_sub_cancel_left,dist_eq_norm,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)),he]
  by_cases h : ‖(x-c)+t • Y x‖=0
  · rw [h,zero_pow (by decide)] at hs
    have h0 : ‖x-c‖=0 := by nlinarith [sq_nonneg ‖x-c‖,mul_nonneg (sq_nonneg t) (sq_nonneg ‖Y x‖)]
    simp [h,h0]
  · exact div_mul_cancel₀ _ h

theorem tangentMotion_velocity (c : Plane) (Y : Plane → Plane) (h0 : Y c=0) (x : Plane) :
    HasDerivAt (fun t => tangentMotion c Y (t,x)) (Y x) 0 := by
  by_cases he : x=c
  · subst x
    simpa [h0,tangentMotion] using (hasDerivAt_const (0:ℝ) c)
  let n := x-c
  have hn : 0<‖n‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  let k := fun t : ℝ => ‖n‖^2+t^2*‖Y x‖^2
  have hk : HasDerivAt k 0 0 := by simpa [k] using (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (‖Y x‖^2)).const_add (‖n‖^2)
  have hk0 : k 0=‖n‖^2 := by simp [k]
  have hsk : HasDerivAt (fun t => Real.sqrt (k t)) 0 0 := by simpa using hk.sqrt (hk0 ▸ (sq_pos_of_pos hn).ne')
  have hsk0 : Real.sqrt (k 0)=‖n‖ := by rw [hk0,Real.sqrt_sq hn.le]
  have hscale : HasDerivAt (fun t => ‖n‖/Real.sqrt (k t)) 0 0 := by
    simpa using (hasDerivAt_const (0:ℝ) ‖n‖).fun_div hsk (hsk0 ▸ hn.ne')
  have hpath : HasDerivAt (fun t : ℝ => n+t • Y x) (Y x) 0 := by simpa using ((hasDerivAt_id (0:ℝ)).smul_const (Y x)).const_add n
  have h := (hscale.fun_smul hpath).const_add c
  change HasDerivAt (fun t : ℝ => c + (‖n‖/Real.sqrt (k t)) • (n+t • Y x)) (Y x) 0
  simpa only [hsk0,div_self hn.ne',one_smul,zero_smul,add_zero,zero_add] using h

private theorem fixed_sphere_maps_closedBall (c : Plane) (e : Plane ≃ₜ Plane) (hc : e c=c)
    (hfix : ∀ y ∈ sphere c 1, e y=y) : ∀ x ∈ closedBall c 1, e x ∈ closedBall c 1 := by
  intro x hx
  by_cases h : dist x c=1
  · simpa only [hfix x (mem_sphere.mpr h)] using hx
  have hin : dist x c<1 := lt_of_le_of_ne hx h
  by_contra hn
  let x' := fun t : ℝ => t • (x-c)+c
  let f := fun t : ℝ => dist (e (x' t)) c
  have hf : Continuous f := by dsimp [f,x']; fun_prop
  have h0 : f 0=0 := by simp [f,x',hc]
  have h1 : f 1=dist (e x) c := by simp [f,x']
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (f:=f) (zero_le_one' ℝ) hf.continuousOn
    (show (1:ℝ)∈Icc (f 0) (f 1) from ⟨by rw [h0]; norm_num,by rw [h1]; exact (lt_of_not_ge hn).le⟩)
  have hz := hfix (e (x' t)) (mem_sphere.mpr he)
  have he' : e (x' t)=x' t := e.injective hz
  have hdist : dist (x' t) c<1 := by
    simp only [x',dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hin
  change dist (e (x' t)) c=1 at he
  rw [he'] at he
  exact hdist.ne he

theorem fixed_sphere_image_disk (c : Plane) (e : Plane ≃ₜ Plane) (hc : e c=c)
    (hfix : ∀ y ∈ sphere c 1, e y=y) : e '' closedBall c 1=closedBall c 1 := by
  refine subset_antisymm (image_subset_iff.mpr (fixed_sphere_maps_closedBall c e hc hfix)) ?_
  intro x hx
  have hi : e.symm c=c := e.symm_apply_eq.mpr hc.symm
  have hf (y : Plane) (hy : y∈sphere c 1) : e.symm y=y := e.symm_apply_eq.mpr (hfix y hy).symm
  exact ⟨e.symm x,fixed_sphere_maps_closedBall c e.symm hi hf x hx,e.apply_symm_apply x⟩

private theorem local_preservation {D K U : Set Plane} (e : Plane ≃ₜ Plane)
    (hfix : ∀ x ∉ U, e x=x) (hU : ∀ x ∈ U, x∈K ↔ x∈D) (hD : e '' D=D) : e '' K=K := by
  refine subset_antisymm ?_ (local_inclusion e hfix hU hD.symm.subset)
  rintro y ⟨x,hx,rfl⟩
  by_cases hy : e x∈U
  · have hh : x ∈ U := by by_contra hn; exact hn (hfix x hn ▸ hy)
    exact (hU _ hy).mpr (hD ▸ mem_image_of_mem e ((hU x hh).mp hx))
  · have he : e x=x := e.injective (hfix (e x) hy)
    rwa [he]

theorem tangent_component_preserves {r : ℝ} (hr : r ∈ Icc rLo rHi) {u : Fin 3 → Plane} (hu : IsEquilateralFrame u)
    (s : Side) {Y : Plane → Plane} (hs : ContDiff ℝ ∞ Y) (hk : HasCompactSupport Y)
    (hc : sideCenter r u s∉tsupport Y) (hsupp : Function.support Y ⊆ patch r u s)
    (ho : ∀ x, inner ℝ (Y x) (x-sideCenter r u s)=0) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ T : Deformation,
      (T.map : Plane → Plane)=(fun x => tangentMotion (sideCenter r u s) Y (t,x)) ∧
      T.regular=univ ∧ T.map '' circularHexagon r u=circularHexagon r u := by
  let c := sideCenter r u s
  have hκ : ∀ t x, x∉tsupport Y → tangentMotion c Y (t,x)=x :=
    fun t x hx => motion_zero_field c Y t (image_eq_zero_of_notMem_tsupport hx)
  filter_upwards [eventual_deformation_smooth (tangentMotion_smooth c hs hc) hk hκ (tangentMotion_zero c Y)] with t ht
  obtain ⟨T,hT,hreg⟩ := ht
  refine ⟨T,hT,hreg,local_preservation (D:=closedBall c 1) (U:=patch r u s) T.map ?_ (fun _ hx => patch_disk hr hu s hx) ?_⟩
  · intro x hx
    have h : Y x=0 := Function.notMem_support.mp (mt (fun hy => hsupp hy) hx)
    rw [hT]; exact motion_zero_field c Y t h
  · have hdist (x : Plane) : dist (T.map x) c=dist x c := by rw [hT]; exact tangentMotion_preserves_radius c Y ho t x
    ext y
    obtain ⟨x,rfl⟩ := T.map.surjective y
    rw [T.map.injective.mem_set_image,mem_closedBall,mem_closedBall,hdist]

private theorem residual_preserves {r : ℝ} (hr : r ∈ Icc rLo rHi) {u : Fin 3 → Plane} (hu : IsEquilateralFrame u)
    (s : Side) {N : Plane → Plane} (hs : ContDiff ℝ ∞ N) (hk : HasCompactSupport N)
    (hc : N (sideCenter r u s)=0) (hsupp : Function.support N ⊆ patch r u s)
    (hN : ∀ x ∈ sphere (sideCenter r u s) 1, N x=0) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ T : Deformation, (T.map : Plane → Plane)=(fun x => x+t • N x) ∧
      T.regular=univ ∧ T.map '' circularHexagon r u=circularHexagon r u := by
  filter_upwards [eventual_deformation_add N (hs.of_le (by simp)) hk] with t ht
  obtain ⟨T,hT,hreg⟩ := ht
  let c := sideCenter r u s
  refine ⟨T,hT,hreg,local_preservation (D:=closedBall c 1) (U:=patch r u s) T.map ?_ (fun _ hx => patch_disk hr hu s hx) ?_⟩
  · intro x hx
    have hz : N x=0 := Function.notMem_support.mp (mt (fun hy => hsupp hy) hx)
    rw [hT]; simp [hz]
  · apply fixed_sphere_image_disk
    · rw [hT]; simp [c,hc]
    · intro x hx
      rw [hT]; simp [hN x hx]

theorem exists_preserving_motion {r : ℝ} (hr : r ∈ Icc rLo rHi) {u : Fin 3 → Plane} (hu : IsEquilateralFrame u)
    (s : Side) {V : Plane → Plane} (hs : ContDiff ℝ ∞ V) (hk : HasCompactSupport V)
    (hc : sideCenter r u s∉tsupport V) (hp : Function.support V ⊆ patch r u s)
    (ho : ∀ x ∈ sphere (sideCenter r u s) 1, inner ℝ (V x) (x-sideCenter r u s)=0) :
    ∃ F : ℝ × Plane → Plane, ContDiff ℝ ∞ F ∧ (∀ x, F (0,x)=x) ∧
      (∀ t x, x∉tsupport V → F (t,x)=x) ∧ (∀ x, HasDerivAt (fun t => F (t,x)) (V x) 0) ∧
      ∀ᶠ t : ℝ in 𝓝 0, ∃ T : Deformation, (T.map : Plane → Plane)=(fun x => F (t,x)) ∧
        T.regular=univ ∧ T.map '' circularHexagon r u=circularHexagon r u := by
  let c := sideCenter r u s
  let Y := tangentPart c V
  let N := fun x => V x-Y x
  have hYs := tangentPart_smooth c hs hc
  have hSY : Function.support Y ⊆ Function.support V := tangentPart_support c V
  have hYK : tsupport Y ⊆ tsupport V := closure_mono hSY
  have hYc : c∉tsupport Y := mt (fun h => hYK h) hc
  have hYz : Y c=0 := image_eq_zero_of_notMem_tsupport hYc
  have hNs : ContDiff ℝ ∞ N := hs.sub hYs
  have hSN : Function.support N ⊆ Function.support V := by
    intro x hx
    by_contra hn
    exact hx (by simp only [N, Function.notMem_support.mp hn, Function.notMem_support.mp (mt (fun h => hSY h) hn),sub_zero])
  have hNc : N c=0 := by rw [show N c=V c-Y c from rfl,hYz,sub_zero]; exact image_eq_zero_of_notMem_tsupport hc
  have hNz (x) (hx : x∈sphere c 1) : N x=0 := by simp [N,Y,tangentPart,ho x hx,c]
  let R := tangentMotion c Y
  let F := fun z : ℝ × Plane => R z+z.1 • N (R z)
  have hRs := tangentMotion_smooth c hYs hYc
  have hFs : ContDiff ℝ ∞ F := hRs.add (contDiff_fst.smul (hNs.comp hRs))
  have hF0 (x : Plane) : F (0,x)=x := by simp [F,R,tangentMotion_zero]
  have hFix (t : ℝ) (x : Plane) (hx : x∉tsupport V) : F (t,x)=x := by
    have hy : Y x=0 := image_eq_zero_of_notMem_tsupport (mt (fun h => hYK h) hx)
    have hv : V x=0 := image_eq_zero_of_notMem_tsupport hx
    simp [F,R,motion_zero_field c Y t hy,N,hv,hy]
  refine ⟨F,hFs,hF0,hFix,?_,?_⟩
  · intro x
    have hR := tangentMotion_velocity c Y hYz x
    have hNx := (hNs.differentiable (by simp) (R (0,x))).hasFDerivAt.comp_hasDerivAt 0 hR
    have h := hR.fun_add ((hasDerivAt_id (0:ℝ)).fun_smul hNx)
    change HasDerivAt (fun t => R (t,x)+t • N (R (t,x))) (V x) 0
    have hv : Y x + (V x -Y x)=V x := by abel
    simpa only [id_eq,zero_smul,one_smul,add_zero,zero_add,Function.comp_apply,R,tangentMotion_zero,N,hv] using h
  · filter_upwards [eventual_deformation_smooth hFs hk hFix hF0,
      tangent_component_preserves hr hu s hYs (hk.mono hSY) hYc (hSY.trans hp) (tangentPart_orthogonal c V),
      residual_preserves hr hu s hNs (hk.mono hSN) hNc (hSN.trans hp) hNz] with t hF hY hN
    obtain ⟨T,hT,hreg⟩ := hF
    obtain ⟨S,hS,_,hSD⟩ := hY
    obtain ⟨L,hL,_,hLD⟩ := hN
    refine ⟨T,hT,hreg,?_⟩
    rw [show (T.map : Plane → Plane)=L.map ∘ S.map by rw [hT,hS,hL]; rfl,image_comp,hSD,hLD]

end BlaschkeLebesgue.TangentDiskMotion

end

section

open Set Metric Filter OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.H2Endpoints BlaschkeLebesgue.CircularHexagons BlaschkeLebesgue.Caps BlaschkeLebesgue.CircularSectors BlaschkeLebesgue.CircleReflection

open BlaschkeLebesgue.HexagonCoefficients BlaschkeLebesgue.LocalDiskWork BlaschkeLebesgue.ReflectedBoundaryStress

open scoped Topology

namespace BlaschkeLebesgue.ArcPatches

private theorem wedge_interior {a b : Plane} (hsp : ∀ z : Plane, ∃ l m : ℝ, z=l • a+m • b)
    {l m : ℝ} (hl : 0<l) (hm : 0 < m) : l • a+m • b ∈ interior (wedge a b) := by
  let L : (ℝ × ℝ) →ₗ[ℝ] Plane := {
    toFun := fun p => p.1 • a+p.2 • b
    map_add' := fun x y => by simp [add_smul]; abel
    map_smul' := fun t x => by simp [smul_add,smul_smul] }
  have hsur : Function.Surjective L.toContinuousLinearMap := by
    intro z
    obtain ⟨q,p,h⟩ := hsp z
    exact ⟨(q,p),h.symm⟩
  let P := (Ioi (0:ℝ)) ×ˢ Ioi (0:ℝ)
  have ho : IsOpen (L.toContinuousLinearMap '' P) := L.toContinuousLinearMap.isOpenMap hsur P (isOpen_Ioi.prod isOpen_Ioi)
  have hsub : L.toContinuousLinearMap '' P ⊆ wedge a b := fun _ ⟨p,hp,he⟩ => ⟨p.1,p.2,hp.1.le,hp.2.le,he.symm⟩
  exact interior_maximal hsub ho (mem_image_of_mem L.toContinuousLinearMap (show (l,m)∈P from ⟨hl,hm⟩))

private theorem unique_radial_hit {a c : Plane} (ha : dist a c=1) (hc : ‖c‖<1) {v : ℝ} (hv : 0≤v)
    (h : dist (v • a) c=1) : v=1 := by
  have h1 := norm_sub_square a c
  have h2 := norm_sub_square (v • a) c
  rw [← dist_eq_norm,ha] at h1
  rw [← dist_eq_norm,h,norm_smul_of_nonneg hv,real_inner_smul_left] at h2
  have hn : 0<1-‖c‖^2 := by nlinarith [sq_lt_sq' (by linarith [norm_nonneg c] : -1<‖c‖) hc]
  have hp : 0<v*‖a‖^2+(1-‖c‖^2) := by linarith [mul_nonneg hv (sq_nonneg ‖a‖)]
  have he : (v-1)*(v*‖a‖^2+(1-‖c‖^2))=0 := by linear_combination v*h1 - h2
  exact sub_eq_zero.mp (mul_eq_zero.mp he |>.resolve_right hp.ne')

theorem span_axes {e f : Plane} (he : ‖e‖=1) (hf : ‖f‖=1) (hef : inner ℝ e f=1/2) (z : Plane) :
    ∃ l m : ℝ, z=l • e+m • f := by
  have hi : LinearIndependent ℝ ![e,f] := by
    rw [linearIndependent_fin2]
    change f≠0 ∧ ∀ t : ℝ, t • f ≠ e
    refine ⟨norm_ne_zero_iff.mp (hf.trans_ne one_ne_zero),?_⟩
    intro t ht
    have heq := congrArg (fun y => inner ℝ y f) ht
    change inner ℝ (t • f) f = inner ℝ e f at heq
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hf,hef] at heq
    have ht' : t=1/2 := by linarith
    have hnorm := congrArg norm ht
    rw [norm_smul,hf,he,ht'] at hnorm
    norm_num at hnorm
  have hsp := hi.span_eq_top_of_card_eq_finrank (by simp [finrank_euclideanSpace])
  rw [Matrix.range_cons_cons_empty] at hsp
  obtain ⟨l,m,h⟩ := Submodule.mem_span_pair.mp (show z∈Submodule.span ℝ {e,f} from hsp ▸ Submodule.mem_top)
  exact ⟨l,m,h.symm⟩

private theorem mem_wedge_interior {r : ℝ} (hr : r ∈ Icc rLo rHi) {u : Fin 3 → Plane} (hu : IsEquilateralFrame u)
    (s : Side) {x : Plane} (hx : x∈sideArc r u s) (ha : x≠(1-r) • u s.val.1) (hb : x≠(-r) • u s.val.2) :
    x ∈ interior (sideWedge r u s) := by
  let e := u s.val.1
  let f := -u s.val.2
  let A := (1-r) • e
  let B := r • f
  let c := sideCenter r u s
  have hB : (-r) • u s.val.2=B := by simp [B,f]
  have hR : 0<1-r := by have := hr.2; dsimp [rHi] at this; linarith
  have hpos := minRadius_pos.trans_le hr.1
  have hf : ‖f‖=1 := by simp [f,hu.1]
  have hef : inner ℝ e f=1/2 := by dsimp [e,f]; rw [inner_neg_right,frame_inner hu s.property]; ring
  have hab := arc_center_geometry hr.1 hr.2 (hu.1 s.val.1) hf hef
  have hA' : dist A c=1 := hab.1
  have hB' : dist B c=1 := hab.2.1
  have hc : ‖c‖<1 := by simpa [c,mem_ball] using (side_sector hr.1 hr.2 hu s).1
  have hW : sideWedge r u s = wedge A B := by change wedge _ ((-r) • u s.val.2)=_; rw [hB]
  obtain ⟨l,m,hl,hm,h⟩ := hW ▸ hx.1
  have hl' : 0<l := by
    by_contra! hn
    have heq : x=m • B := by simpa [le_antisymm hn hl] using h
    have hu' := unique_radial_hit hB' hc hm (heq ▸ hx.2)
    exact hb (by rw [heq,hu',one_smul,hB])
  have hm' : 0 < m := by
    by_contra! hn
    have heq : x=l • A := by simpa [le_antisymm hn hm] using h
    have hu' := unique_radial_hit hA' hc hl (heq ▸ hx.2)
    exact ha (by rw [heq,hu',one_smul])
  rw [hW,h]
  apply wedge_interior _ hl' hm'
  intro z
  obtain ⟨a,b,hab'⟩ := span_axes (hu.1 s.val.1) hf hef z
  exact ⟨a/(1-r),b/r,by simp [A,B,smul_smul,hR.ne',hpos.ne',hab',e]⟩

theorem open_arc_in_patch {r : ℝ} (hr : r ∈ Icc rLo rHi) {u : Fin 3 → Plane} (hu : IsEquilateralFrame u)
    (s : Side) {x : Plane} (hx : x∈sideArc r u s) (ha : x≠(1-r) • u s.val.1) (hb : x≠(-r) • u s.val.2) :
    x∈patch r u s := by
  let E := sideReflection r u s
  have h := side_reflection hr.1 hr.2 hu s
  have hS : E '' sideArc r u s=sideArc r u s := h.2.2.2.2.1
  refine ⟨mem_wedge_interior hr hu s hx ha hb,mem_wedge_interior hr hu s (hS ▸ mem_image_of_mem E hx) ?_ ?_⟩
  · exact fun he => hb (E.injective (he.trans h.2.1.symm))
  · exact fun he => ha (E.injective (he.trans h.1.symm))

end BlaschkeLebesgue.ArcPatches

end

section

open Set Metric Filter MeasureTheory OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.Caps BlaschkeLebesgue.CircularSectors BlaschkeLebesgue.CircularHexagons

open BlaschkeLebesgue.CircleRadii BlaschkeLebesgue.RadialDeformation BlaschkeLebesgue.HexagonCoefficients

open BlaschkeLebesgue.HexagonStressTensor BlaschkeLebesgue.ReflectedBoundaryStress BlaschkeLebesgue.LocalDiskWork

open BlaschkeLebesgue.TangentDiskMotion BlaschkeLebesgue.ShapeVariation

open scoped Topology ContDiff

namespace BlaschkeLebesgue.LocalizedRadiusWork

theorem velocity_sector_smooth {r : ℝ} (hr : r ∈ Ioo rLo rHi) (d : ℝ) {u : Fin 3 → Plane} (hu : IsEquilateralFrame u)
    (s : Side) {x : Plane} (hx : x∈interior (sideCone u s)) (h0 : x≠0) : ContDiffAt ℝ ∞ (velocity hr d hu) x := by
  let F : ℝ × Plane → Plane := fun z => branch r (r+d*z.1) u s z.2
  have ht : ∀ᶠ t : ℝ in 𝓝 0, r+d*t ∈ Ioo rLo rHi :=
    (show Continuous (fun t : ℝ => r+d*t) by fun_prop).continuousAt (isOpen_Ioo.mem_nhds (by simpa using hr))
  have hs (y : Plane) (hy : y≠0) : ContDiffAt ℝ ∞ F (0,y) :=
    branch_param_smooth contDiffAt_const (by fun_prop) contDiffAt_snd hr (by simpa using hr) hy hu s
  have hV : velocity hr d hu =ᶠ[𝓝 x] (fun y => rate F (0,y)) := by
    filter_upwards [isOpen_interior.mem_nhds hx,isOpen_ne.mem_nhds h0] with y hy hy0
    exact ((time_derivative (hs y hy0)).congr_of_eventuallyEq (ht.mono fun _ hv => local_branch hr hv hu s (interior_subset hy))).deriv
  exact ((rate_smooth (hs x h0)).comp x (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq hV

theorem actual_remainder_is_stationary {r : ℝ} (hr : r ∈ Ioo rLo rHi) (d : ℝ) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) (s : Side) (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hk : HasCompactSupport χ) (hp : tsupport χ ⊆ patch r u s) (h0 : (0:Plane)∉tsupport χ)
    (hc : sideCenter r u s∉tsupport χ) :
    let c := sideCenter r u s
    let V := fun x => χ x • velocity hr d hu x-radialField c (fun y => χ y*affineSpeed r d u s y) x
    ∃ F : ℝ × Plane → Plane, ContDiff ℝ ∞ F ∧ (∀ x, F (0,x)=x) ∧
      (∀ t x, x∉tsupport V → F (t,x)=x) ∧ (∀ x, HasDerivAt (fun t => F (t,x)) (V x) 0) ∧
      ∀ᶠ t : ℝ in 𝓝 0, ∃ T : Deformation, (T.map : Plane → Plane)=(fun x => F (t,x)) ∧
        T.regular=univ ∧ T.map '' circularHexagon r u=circularHexagon r u := by
  let c := sideCenter r u s
  let V := fun x => χ x • velocity hr d hu x-radialField c (fun y => χ y*affineSpeed r d u s y) x
  have hsz {x : Plane} (hx : χ x=0) : V x=0 := by simp [V,radialField,hx]
  have hsub : Function.support V ⊆ Function.support χ := fun _ hy => mt hsz hy
  have hSV : tsupport V ⊆ tsupport χ := closure_mono hsub
  have hvs : ContDiff ℝ ∞ V := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport χ
    · have hW := (hp hx).1
      have h1 : r<1 := by have := hr.2; dsimp [rHi] at this; linarith
      rw [wedge_eq_sideCone (minRadius_pos.trans hr.1) h1] at hW
      have hvel := velocity_sector_smooth hr d hu s hW (fun he => h0 (he ▸ hx))
      have hspd : ContDiff ℝ ∞ (affineSpeed r d u s) := contDiff_const.mul (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const))
      exact (hχ.contDiffAt.smul hvel).sub ((hχ.contDiffAt.mul hspd.contDiffAt).smul (contDiffAt_id.sub contDiffAt_const))
    · apply (contDiffAt_const (c:=(0:Plane))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy using hsz (image_eq_zero_of_notMem_tsupport hy)
  apply exists_preserving_motion ⟨hr.1.le,hr.2.le⟩ hu s hvs (hk.mono hsub) (mt (fun h => hSV h) hc)
    (hsub.trans ((subset_tsupport χ).trans hp))
  intro x hx
  by_cases hz : χ x=0
  · rw [hsz hz]; simp
  · exact localized_normal_match hr d hu s χ ⟨interior_subset (hp (subset_tsupport χ hz)).1,hx⟩

end BlaschkeLebesgue.LocalizedRadiusWork

end

section

open Set Metric Filter MeasureTheory OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.Caps BlaschkeLebesgue.CircularSectors BlaschkeLebesgue.CircularHexagons

open BlaschkeLebesgue.CircleReflection BlaschkeLebesgue.HexagonCoefficients BlaschkeLebesgue.ReflectedBoundaryStress

open BlaschkeLebesgue.LocalDiskWork BlaschkeLebesgue.AmbientMotion BlaschkeLebesgue.LocalizedRadiusWork

open BlaschkeLebesgue.HexagonStressTensor BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.AmbientCoefficients

open scoped Topology ContDiff

namespace BlaschkeLebesgue.PairedArcWork

noncomputable def normalFamily (c : Plane) (η : Plane → ℝ) (hη : ContDiff ℝ ∞ η)
    (hk : HasCompactSupport η) : SmoothMotion where
  map z := radialMotion c η z.1 z.2
  smooth := contDiff_snd.add (contDiff_fst.smul ((hη.comp contDiff_snd).smul (contDiff_snd.sub contDiff_const)))
  compact := tsupport η
  isCompact := hk
  fixed := fun _ _ hx => by simp [radialMotion,radialField,image_eq_zero_of_notMem_tsupport hx]
  at_zero := by intro x; simp [radialMotion]

theorem normalFamily_velocity (c : Plane) (η : Plane → ℝ) (hη : ContDiff ℝ ∞ η) (hk : HasCompactSupport η) :
    (normalFamily c η hη hk).initialVelocity=radialField c η := by
  funext x
  exact (time_derivative ((normalFamily c η hη hk).smooth.contDiffAt)).unique (radialMotion_velocity c η x)

def Outward (K : Set Plane) (F : SmoothMotion) : Prop :=
  ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ T : Deformation,
    (T.map : Plane → Plane)=(fun y => F.map (t,y)) ∧ T.regular=univ ∧ K ⊆ T.map '' K

def Stationary (K : Set Plane) (F : SmoothMotion) : Prop :=
  ∀ᶠ t : ℝ in 𝓝 0, ∃ T : Deformation,
    (T.map : Plane → Plane)=(fun y => F.map (t,y)) ∧ T.regular=univ ∧ T.map '' K=K

theorem paired_decomposition {r d : ℝ} (hr : r ∈ Ioo rLo rHi) (hd : 0<d) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) (s : Side) {χ : Plane → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hk : HasCompactSupport χ) (hpos : ∀ x, 0≤χ x)
    (hp : tsupport χ ⊆ patch r u s) (h0 : (0:Plane)∉tsupport χ)
    (h0' : sideReflection r u s 0 ∉tsupport χ) (hc : sideCenter r u s ∉tsupport χ)
    (hs : ∀ x ∈ sphere (sideCenter r u s) 1, χ x≠0 →
      x∈halfArc (sideArc r u s) ((-r) • u s.val.2) ((1-r) • u s.val.1)) :
    let E := sideReflection r u s
    let K := circularHexagon r u
    ∃ B A R S : SmoothMotion, Outward K B ∧ Outward K A ∧ Outward K R ∧ Stationary K S ∧
      (∀ t x, E (B.map (t,E x))=A.map (t,x)) ∧
      (∀ t x, x∉tsupport χ → B.map (t,x)=x) ∧
      (∀ t x, E x∉tsupport χ → A.map (t,x)=x ∧ R.map (t,x)=x) ∧
      (∀ x, (χ x+χ (E x)) • velocity hr d hu x =
        S.initialVelocity x+B.initialVelocity x-A.initialVelocity x+R.initialVelocity x) := by
  let E := sideReflection r u s
  let c := sideCenter r u s
  let v := affineSpeed r d u s
  let ψ := χ ∘ E.toHomeomorph
  let τ := fun y => χ y+ψ y
  have hE : ContDiff ℝ ∞ (E : Plane → Plane) := E.toAffineIsometry.toContinuousAffineMap.contDiff
  have hψ : ContDiff ℝ ∞ ψ := hχ.comp hE
  have hkψ : HasCompactSupport ψ := hk.comp_homeomorph E.toHomeomorph
  have hτ : ContDiff ℝ ∞ τ := hχ.add hψ
  have hkτ : HasCompactSupport τ := hk.add hkψ
  have hts : tsupport ψ = E ⁻¹' tsupport χ := tsupport_comp_eq_preimage χ E.toHomeomorph
  have hpψ : tsupport ψ ⊆ patch r u s := fun x hx => reflected_patch.mp (hp ((Set.ext_iff.mp hts x).mp hx))
  have hτs : tsupport τ ⊆ tsupport χ ∪ tsupport ψ := tsupport_add χ ψ
  have hpτ := hτs.trans (union_subset hp hpψ)
  have hcE : E c=c := (side_reflection hr.1.le hr.2.le hu s).2.2.2.1
  have h0τ : (0:Plane)∉tsupport τ := fun h => (hτs h).elim h0 (fun h' => h0' ((Set.ext_iff.mp hts 0).mp h'))
  have hcτ : c∉tsupport τ := fun h => (hτs h).elim hc (fun h' => hc (by change c∈tsupport χ; rw [←hcE]; exact (Set.ext_iff.mp hts c).mp h'))
  have hv : ContDiff ℝ ∞ v := contDiff_const.mul (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const))
  let ηB := fun x => χ x*v x
  let ηA := fun x => ψ x*v (E x)
  let ηR := fun x => ψ x*(v x+v (E x))
  have hB : ContDiff ℝ ∞ ηB := hχ.mul hv
  have hA : ContDiff ℝ ∞ ηA := hψ.mul (hv.comp hE)
  have hR : ContDiff ℝ ∞ ηR := hψ.mul (hv.add (hv.comp hE))
  have hkB : HasCompactSupport ηB := hk.mul_right
  have hkA : HasCompactSupport ηA := hkψ.mul_right
  have hkR : HasCompactSupport ηR := hkψ.mul_right
  let B := normalFamily c ηB hB hkB
  let A := normalFamily c ηA hA hkA
  let R := normalFamily c ηR hR hkR
  let V := fun x => τ x • velocity hr d hu x-radialField c (fun y => τ y*v y) x
  have hV : HasCompactSupport V := hkτ.mono (fun x hi hn => hi (by simp [V,radialField,show τ x=0 from hn]))
  obtain ⟨G,hG,hG0,hGf,hGv,hGs⟩ := actual_remainder_is_stationary hr d hu s τ hτ hkτ hpτ h0τ hcτ
  let S : SmoothMotion := ⟨G,hG,tsupport V,hV,hGf,hG0⟩
  have hS (x : Plane) : S.initialVelocity x=V x := (time_derivative (S.smooth.contDiffAt)).unique (hGv x)
  have ho := outward_weights hr hd hu s hpos hs
  have hr' : r ∈ Icc rLo rHi := ⟨hr.1.le,hr.2.le⟩
  refine ⟨B,A,R,S,local_normal_outward hr' hu s (hB.of_le (by simp)) hkB
    ((Function.support_mul_subset_left ..).trans ((subset_tsupport χ).trans hp)) (fun y hy => (ho y hy).1),
    local_normal_outward hr' hu s (hA.of_le (by simp)) hkA
    ((Function.support_mul_subset_left ..).trans ((subset_tsupport ψ).trans hpψ)) (fun y hy => (ho y hy).2.1),
    local_normal_outward hr' hu s (hR.of_le (by simp)) hkR
    ((Function.support_mul_subset_left ..).trans ((subset_tsupport ψ).trans hpψ)) (fun y hy => (ho y hy).2.2),
    hGs,(fun t x => transfer_conjugacy hr' d t hu s χ x),?_,?_,?_⟩
  · intro t x hx
    simp [B,normalFamily,radialMotion,radialField,ηB,image_eq_zero_of_notMem_tsupport hx]
  · intro t x hx
    have hz : ψ x=0 := image_eq_zero_of_notMem_tsupport ((Set.ext_iff.mp hts x).not.mpr hx)
    simp [A,R,normalFamily,radialMotion,radialField,ηA,ηR,hz]
  · intro x
    rw [hS,show B.initialVelocity=radialField c ηB from normalFamily_velocity ..,
      show A.initialVelocity=radialField c ηA from normalFamily_velocity ..,
      show R.initialVelocity=radialField c ηR from normalFamily_velocity ..]
    have hf : radialField c (fun y => τ y*v y) x=radialField c ηB x-radialField c ηA x+radialField c ηR x :=
      field_split r d u s χ x
    change τ x • velocity hr d hu x = (τ x • velocity hr d hu x - _) + _ - _ + _
    rw [hf]
    abel

end BlaschkeLebesgue.PairedArcWork

end

section

open Set Filter Function MeasureTheory Metric Topology

open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.PairedArcWork

open BlaschkeLebesgue.AmbientCoefficients BlaschkeLebesgue.MixedBoundaryTests

namespace BlaschkeLebesgue.ExchangeTests

private theorem constant_strong {p : ℝ} {V : Type} [NormedAddCommGroup V] {u : Plane→V}
    (hu : MemLp u (ENNReal.ofReal p) volume) : Strong p (fun _ => u) u :=
  ⟨fun _ => hu,hu,by simp⟩

private theorem outward_sequence (F : SmoothMotion) {K : Set Plane} (hO : Outward K F) :
    ∃ (t : ℕ→ℝ) (T : ℕ→Deformation) (C : ℝ), F.Sequence t T C ∧ ∀ i, K⊆(T i).map '' K := by
  apply F.exists_sequence (P := fun _ T => K⊆T.map '' K)
  filter_upwards [hO] with t ht
  obtain ⟨T,hm,hr,hi⟩ := ht
  exact ⟨T,⟨hm,hr⟩,hi⟩

theorem exchange_work (F : SmoothMotion) {K L O S : Set Plane} (hK : IsCompact K) (hL : IsCompact L)
    (hcK : Convex ℝ K) (hcL : Convex ℝ L) (hinK : (interior K).Nonempty) (hinL : (interior L).Nonempty)
    (hS : IsCompact S) (hO : IsOpen O) (hSO : S⊆O) (hagree : ∀ x∈O, x∈K ↔ x∈L)
    (hfix : ∀ t : ℝ, ∀ x∉S, F.map (t,x)=x) (hout : Outward K F) {p : ℝ} (hp : 1<p)
    {u b : Plane→ℝ} {G B : Plane→Plane→L[ℝ]ℝ} (hu : ZeroTraceTrial K p u G) (hb : ZeroTraceTrial L p b B)
    (hum : Measurable u) (hbm : Measurable b) (hun : ∀ᵐ x, 0≤u x) (hbn : ∀ᵐ x, 0≤b x)
    (horder : ∀ᵐ x, x∈O → b x≤u x) (hlam : firstEigenvalue L p=firstEigenvalue K p)
    (hminu : signedEnergy p (firstEigenvalue K p) u G=0) (hminb : signedEnergy p (firstEigenvalue K p) b B=0) :
    stressWork p (firstEigenvalue K p) u G (fderiv ℝ F.initialVelocity) ≤
      stressWork p (firstEigenvalue K p) b B (fderiv ℝ F.initialVelocity) := by
  obtain ⟨χ,hχ,hχc,hχO,hχS,hχb⟩ := smooth_cutoff hS hO hSO
  obtain ⟨t,T,C,H,hinc⟩ := outward_sequence F hout
  let a (i : ℕ) := u ∘ (T i).map
  let A (i : ℕ) := transportedField (T i).map.symm G
  let lam := firstEigenvalue K p
  let W (i : ℕ) := a i+amount χ (a i) b
  let WG (i : ℕ) := A i+amountG χ (a i) b (A i) B
  obtain ⟨ha,hA⟩ := H.pullback_strong hK hp.le hu
  have hcut : ∀ᵐ x, χ x≠0 → b x≤u x := horder.mono fun _ h hn => h (hχO (subset_tsupport _ hn))
  obtain ⟨hW,hWG⟩ := upper_strong_domains hK hL hp.le ha hA (fun i => hum.comp (T i).map.continuous.measurable)
    hum hbm hu hb hχ hχc hχb hcut
  have hleft := moving_stress_limit hp H.material lam hW hWG
  have hright := moving_stress_limit hp H.material lam (constant_strong hb.1) (constant_strong hb.2.1)
  apply le_of_tendsto_of_tendsto' hleft hright
  intro i
  apply div_le_div_of_nonneg_right _ (H.material.positive i).le
  exact exchange_difference (T i) hK hL hcK hcL hinK hinL hSO hagree hp.le hu hb hum hbm hun hbn horder
    hlam hminu hminb (H.map_smooth i) (H.symm_smooth i) (H.forward_det_bound i) (H.backward_det_bound i)
    (zero_le_one.trans H.material.one_le) (H.forward_bound i) (H.backward_bound i)
    (fun x hx => (congrFun (H.realizes i).1 x).trans (hfix (t i) x hx)) (hinc i)
    hχ hχc hχO (fun x hx => (hχS x hx).eq_of_nhds) hχb

theorem outward_work (F : SmoothMotion) {K : Set Plane} (hK : IsCompact K) (hcv : Convex ℝ K)
    (hin : (interior K).Nonempty) (hout : Outward K F) {p : ℝ} (hp : 1<p)
    {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ} (hz : ZeroTraceTrial K p u G)
    (hu : Measurable u) (hmin : signedEnergy p (firstEigenvalue K p) u G=0) :
    stressWork p (firstEigenvalue K p) u G (fderiv ℝ F.initialVelocity)≤0 := by
  obtain ⟨t,T,C,H,hinc⟩ := outward_sequence F hout
  obtain ⟨ha,hA⟩ := H.pullback_strong hK hp.le hz
  have hl := moving_stress_limit hp H.material (firstEigenvalue K p) ha hA
  apply le_of_tendsto' hl
  intro i
  exact div_nonpos_of_nonpos_of_nonneg (outward_difference (T i) hK hcv hin hp.le hz hu hmin
    (H.map_smooth i) (H.symm_smooth i) (H.backward_det_bound i) (zero_le_one.trans H.material.one_le)
    (H.forward_bound i) (hinc i)) (H.material.positive i).le

theorem stationary_work (F : SmoothMotion) {K : Set Plane} (hK : IsCompact K) (hcv : Convex ℝ K)
    (hin : (interior K).Nonempty) (hs : Stationary K F) {p : ℝ} (hp : 1<p)
    {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ} (hz : ZeroTraceTrial K p u G)
    (hu : Measurable u) (hmin : signedEnergy p (firstEigenvalue K p) u G=0) :
    stressWork p (firstEigenvalue K p) u G (fderiv ℝ F.initialVelocity)=0 := by
  have hkeep : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ T : Deformation, F.Realizes t T ∧ T.map '' K=K := by
    filter_upwards [hs.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))] with t ht
    obtain ⟨T,hm,hr,he⟩ := ht
    exact ⟨T,⟨hm,hr⟩,he⟩
  have hout : Outward K F := by
    filter_upwards [hkeep] with t ht
    obtain ⟨T,hm,he⟩ := ht
    exact ⟨T,hm.1,hm.2,he.ge⟩
  apply le_antisymm (outward_work F hK hcv hin hout hp hz hu hmin)
  obtain ⟨t,T,C,H,hdom⟩ := F.exists_sequence (P := fun _ T => T.map '' K=K) hkeep
  have hl := moving_stress_limit hp H.material (firstEigenvalue K p) (constant_strong hz.1) (constant_strong hz.2.1)
  apply ge_of_tendsto' hl
  intro i
  have hw := hz.transport hK hp.le (T i).map ((H.map_smooth i).differentiable one_ne_zero) (H.symm_smooth i)
    (H.forward_det_bound i) (zero_le_one.trans H.material.one_le) (H.backward_bound i)
  rw [hdom i] at hw
  have hn := sobolev_variational_inequality hK hp.le hw
  apply div_nonneg _ (H.material.positive i).le
  rw [hmin,sub_zero,←transport_energy]
  exact sub_nonneg.mpr hn

end BlaschkeLebesgue.ExchangeTests

end

section

open Set Metric Filter Function MeasureTheory

open scoped Topology ContDiff ENNReal

open OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.MixedBoundaryTests

open BlaschkeLebesgue.HexagonStressTensor BlaschkeLebesgue.AmbientCoefficients BlaschkeLebesgue.HexagonCoefficients

open BlaschkeLebesgue.CircularSectors BlaschkeLebesgue.CircleRadii BlaschkeLebesgue.CircularHexagons

open BlaschkeLebesgue.CircleReflection BlaschkeLebesgue.ReflectedBoundaryStress BlaschkeLebesgue.LocalDiskWork

open BlaschkeLebesgue.PairedArcWork BlaschkeLebesgue.ComparisonCells BlaschkeLebesgue.Caps

open BlaschkeLebesgue.ExchangeTests

namespace BlaschkeLebesgue.ArcWorkComparison

def innerPatch (r : ℝ) (a : Fin 3 → Plane) (s : Side) : Set Plane :=
  patch r a s ∩ {x | dist x ((-r) • a s.val.2) < dist x ((1-r) • a s.val.1)}

theorem innerPatch_open (r : ℝ) (a : Fin 3 → Plane) (s : Side) : IsOpen (innerPatch r a s) :=
  (patch_open ..).inter (isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const))

theorem ground_state_arc_exchange {r p : ℝ} (hr : r∈Ioo rLo rHi) {a : Fin 3 → Plane}
    (ha : IsEquilateralFrame a) (s : Side) (hp : 1<p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hum : Measurable u) (hpos : ∀ᵐ x, 0≤u x)
    (hz : ZeroTraceTrial (circularHexagon r a) p u G)
    (hmin : signedEnergy p (firstEigenvalue (circularHexagon r a) p) u G=0)
    (hord : ∀ᵐ x, x∈patch r a s → dist x ((-r) • a s.val.2)≤dist x ((1-r) • a s.val.1) →
      u (sideReflection r a s x)≤u x)
    (B A : SmoothMotion) {S : Set Plane} (hS : IsCompact S) (hSp : S⊆innerPatch r a s)
    (hfix : ∀ t x, x∉S → B.map (t,x)=x) (hout : Outward (circularHexagon r a) B)
    (hconj : ∀ t x, sideReflection r a s (B.map (t,sideReflection r a s x))=A.map (t,x)) :
    stressWork p (firstEigenvalue (circularHexagon r a) p) u G (fderiv ℝ B.initialVelocity) ≤
      stressWork p (firstEigenvalue (circularHexagon r a) p) u G (fderiv ℝ A.initialVelocity) := by
  let K := circularHexagon r a
  let E := sideReflection r a s
  let L := E ⁻¹' K
  let H := actualCell hr.1.le hr.2.le ha s
  have hg := BlaschkeLebesgue.RadialDeformation.hexagon_gaugeBody hr.1.le hr.2.le ha
  have hK : IsCompact K := (isCompact_closedBall (0:Plane) 1).of_isClosed_subset hg.closed hg.outer
  have hi : (interior K).Nonempty := ⟨0,mem_interior_iff_mem_nhds.mpr hg.zero_nhds⟩
  have hL : IsCompact L := E.toHomeomorph.isCompact_preimage.mpr hK
  have hcL : Convex ℝ L := hg.convex.affine_preimage E.toAffineEquiv.toAffineMap
  have hinL : (interior L).Nonempty := by
    change (interior (E.toHomeomorph ⁻¹' K)).Nonempty
    rw [←E.toHomeomorph.preimage_interior]; exact hi.preimage E.surjective
  have hground : ZeroTraceTrial L p (u ∘ E) (reflectedG E G) := H.reflected_trial hK hz
  have hagree (x : Plane) (hx : x∈innerPatch r a s) : x∈K ↔ x∈L := by
    have h1 := patch_disk ⟨hr.1.le,hr.2.le⟩ ha s hx.1
    have h2 := patch_disk ⟨hr.1.le,hr.2.le⟩ ha s (reflected_patch.mpr hx.1)
    have hE : E (sideCenter r a s)=sideCenter r a s := H.fixed_c
    have he := E.isometry.dist_eq x (sideCenter r a s)
    rw [hE] at he
    refine h1.trans (Iff.trans ?_ h2.symm)
    change dist x (sideCenter r a s)≤1 ↔ dist (E x) (sideCenter r a s)≤1
    rw [he]
  have horder : ∀ᵐ x, x∈innerPatch r a s → (u ∘ E) x≤u x :=
    hord.mono fun x hx h => hx h.1 h.2.le
  have hconj' (t : ℝ) (x : Plane) : E (B.map (t,x))=A.map (t,E x) := by
    have h := hconj t (E x)
    change E (B.map (t,E (E x))) = A.map (t,E x) at h
    simpa only [show E (E x)=x from bisect_involutive _ _ x] using h
  have hnn : ∀ᵐ x, 0≤(u ∘ E) x := (rigid_measurePreserving E).quasiMeasurePreserving.ae hpos
  have h := exchange_work B hK hL hg.convex hcL hi hinL hS (innerPatch_open ..) hSp hagree
    hfix hout hp hz hground hum (hum.comp E.continuous.measurable) hpos hnn horder
    (eigenvalue_preimage_rigid K E p) hmin ((signed_energy_rigid E p _ u G).trans hmin)
  exact h.trans_eq (conjugate_stress B A E hconj' p _ u G)

theorem paired_work_bound {r d p : ℝ} (hr : r∈Ioo rLo rHi) (hd : 0<d)
    {a : Fin 3 → Plane} (ha : IsEquilateralFrame a) (s : Side) (hp : 1<p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hum : Measurable u) (hpos : ∀ᵐ x, 0≤u x)
    (hz : ZeroTraceTrial (circularHexagon r a) p u G)
    (hmin : signedEnergy p (firstEigenvalue (circularHexagon r a) p) u G=0)
    (hord : ∀ᵐ x, x∈patch r a s → dist x ((-r) • a s.val.2)≤dist x ((1-r) • a s.val.1) →
      u (sideReflection r a s x)≤u x)
    {χ : Plane → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχn : ∀ x, 0≤χ x) (hs : tsupport χ⊆innerPatch r a s)
    (h0 : (0:Plane)∉tsupport χ) (h0' : sideReflection r a s 0∉tsupport χ) (hc : sideCenter r a s∉tsupport χ) :
    let E := sideReflection r a s
    let w := fun V : Plane → Plane => stressWork p (firstEigenvalue (circularHexagon r a) p) u G (fderiv ℝ V)
    ∃ B A R S : SmoothMotion,
      (∀ x, (χ x+χ (E x)) • velocity hr d ha x =
        S.initialVelocity x+B.initialVelocity x-A.initialVelocity x+R.initialVelocity x) ∧
      w S.initialVelocity+w B.initialVelocity-w A.initialVelocity+w R.initialVelocity≤0 := by
  obtain ⟨B,A,R,S,hB,_,hR,hstat,hconj,hfix,_,hvel⟩ := paired_decomposition hr hd ha s hχ hχc hχn
    (hs.trans inter_subset_left) h0 h0' hc (fun x hcirc hx => by
      have hxs := hs (subset_tsupport χ hx)
      exact ⟨⟨interior_subset hxs.1.1,hcirc⟩,hxs.2.le⟩)
  have hcmp := ground_state_arc_exchange hr ha s hp hum hpos hz hmin hord B A hχc hs hfix hB hconj
  let K := circularHexagon r a
  have hg := BlaschkeLebesgue.RadialDeformation.hexagon_gaugeBody hr.1.le hr.2.le ha
  have hK : IsCompact K := (isCompact_closedBall (0:Plane) 1).of_isClosed_subset hg.closed hg.outer
  have hi : (interior K).Nonempty := ⟨0,mem_interior_iff_mem_nhds.mpr hg.zero_nhds⟩
  have hRwork := outward_work R hK hg.convex hi hR hp hz hum hmin
  have hSwork := stationary_work S hK hg.convex hi hstat hp hz hum hmin
  exact ⟨B,A,R,S,hvel,by dsimp only; linarith⟩

end BlaschkeLebesgue.ArcWorkComparison

end

section

open Set Metric Filter Function MeasureTheory OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.Caps BlaschkeLebesgue.H2Endpoints BlaschkeLebesgue.CircularSectors

open BlaschkeLebesgue.CircleReflection BlaschkeLebesgue.CircleRadii BlaschkeLebesgue.CircleSpeeds

open BlaschkeLebesgue.HexagonCoefficients BlaschkeLebesgue.LocalDiskWork

open BlaschkeLebesgue.ArcPatches BlaschkeLebesgue.ReflectedBoundaryStress

open scoped Topology ContDiff RealInnerProductSpace

namespace BlaschkeLebesgue.ArcIntersections

private theorem frame_dot {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) (i j : Fin 3) :
    ⟪u i,u j⟫ = if i=j then 1 else -1/2 := by
  split_ifs with h
  · rw [h,real_inner_self_eq_norm_sq,hu.1]; norm_num
  · rw [frame_inner hu h]; ring

theorem cone_extrema {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) (s : Side) {x : Plane}
    (hx : x∈sideCone u s) (k : Fin 3) :
    ⟪x,u s.val.2⟫ ≤ ⟪x,u k⟫ ∧ ⟪x,u k⟫ ≤ ⟪x,u s.val.1⟫ := by
  obtain ⟨l,m,hl,hm,rfl⟩ := hx
  simp only [inner_add_left,real_inner_smul_left,inner_neg_left,frame_dot hu,
    if_neg s.property,if_neg s.property.symm]
  split_ifs <;> constructor <;> linarith

private theorem strict_interior_bound {A : Plane →L[ℝ] ℝ} {C : Set Plane} {x : Plane}
    (hA : A≠0) (hn : ∀ y∈C, 0≤A y) (hx : x∈interior C) : 0<A x := by
  refine lt_of_le_of_ne (hn _ (interior_subset hx)) ?_
  intro he
  have hmin : IsLocalMin A x :=
    mem_of_superset (isOpen_interior.mem_nhds hx) (fun y hy => he ▸ hn y (interior_subset hy))
  exact hA (A.fderiv.symm.trans hmin.fderiv_eq_zero)

private theorem nonzero_diff {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) {i j : Fin 3} (hij : i≠j) :
    innerSL ℝ (u i) - innerSL ℝ (u j) ≠ 0 := by
  intro h
  have he := congrArg (fun L : Plane →L[ℝ] ℝ => L (u i)) h
  change ⟪u i,u i⟫-⟪u j,u i⟫=0 at he
  norm_num [frame_dot hu,hij.symm,hu.1] at he

theorem unique_cone {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) {s t : Side} {x : Plane}
    (hs : x∈interior (sideCone u s)) (ht : x∈sideCone u t) : s=t := by
  apply Subtype.ext
  apply Prod.ext
  · by_contra! h
    have hpos := strict_interior_bound (nonzero_diff hu h) (C:=sideCone u s)
      (fun y hy => (by
        change 0≤⟪u s.val.1,y⟫-⟪u t.val.1,y⟫
        linarith [(cone_extrema hu s hy t.val.1).2,real_inner_comm y (u s.val.1),real_inner_comm y (u t.val.1)])) hs
    have hle := (cone_extrema hu t ht s.val.1).2
    change 0<⟪u s.val.1,x⟫-⟪u t.val.1,x⟫ at hpos
    linarith [real_inner_comm x (u s.val.1),real_inner_comm x (u t.val.1)]
  · by_contra! h
    have hpos := strict_interior_bound (nonzero_diff hu h.symm) (C:=sideCone u s)
      (fun y hy => (by
        change 0≤⟪u t.val.2,y⟫-⟪u s.val.2,y⟫
        linarith [(cone_extrema hu s hy t.val.2).1,real_inner_comm y (u s.val.2),real_inner_comm y (u t.val.2)])) hs
    have hle := (cone_extrema hu t ht s.val.2).1
    change 0<⟪u t.val.2,x⟫-⟪u s.val.2,x⟫ at hpos
    linarith [real_inner_comm x (u s.val.2),real_inner_comm x (u t.val.2)]

theorem unique_arc {r : ℝ} (hr : r∈Icc rLo rHi) {u : Fin 3 → Plane} (hu : IsEquilateralFrame u)
    {s t : Side} {x : Plane} (hs : x∈sideArc r u s) (ht : x∈sideArc r u t)
    (ha : x≠(1-r) • u s.val.1) (hb : x≠(-r) • u s.val.2) : s=t := by
  have h := (open_arc_in_patch hr hu s hs ha hb).1
  have hhi : r<1 := by have := hr.2; dsimp [rHi] at this; linarith
  have H := wedge_eq_sideCone (minRadius_pos.trans_le hr.1) hhi u
  rw [H] at h
  exact unique_cone hu h ((H t) ▸ ht.1)

end BlaschkeLebesgue.ArcIntersections

end

section

open Set Metric Filter Function MeasureTheory OMA.S_arxiv_2011_07244

open scoped Topology ContDiff BigOperators

namespace BlaschkeLebesgue.CornerCutoffs

noncomputable def profile (x : Plane) : ℝ := Real.smoothTransition (‖x‖^2-1)

theorem profile_smooth : ContDiff ℝ ∞ profile :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.norm_sq ℝ).sub contDiff_const)

theorem profile_far {x : Plane} (hx : 2≤‖x‖) : profile x=1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [sq_nonneg (‖x‖-2)])

theorem profile_near {x : Plane} (hx : ‖x‖≤1) : profile x=0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [(sq_le_sq₀ (norm_nonneg x) (zero_le_one' ℝ)).mpr hx])

noncomputable def corner (δ : ℝ) (z x : Plane) : ℝ := profile (δ⁻¹ • (x-z))

theorem corner_smooth (δ : ℝ) (z : Plane) : ContDiff ℝ ∞ (corner δ z) :=
  profile_smooth.comp ((contDiff_id.sub contDiff_const).const_smul _)

theorem corner_bounds (δ : ℝ) (z x : Plane) : corner δ z x∈Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

private theorem scaled_norm {δ : ℝ} (hδ : 0<δ) (z x : Plane) :
    ‖δ⁻¹ • (x-z)‖=dist x z/δ := by
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hδ.le),←dist_eq_norm,div_eq_mul_inv,mul_comm]

theorem corner_eq_zero {δ : ℝ} (hδ : 0<δ) {z x : Plane} (hx : dist x z≤δ) : corner δ z x=0 :=
  profile_near (by rw [scaled_norm hδ,div_le_one hδ]; exact hx)

theorem corner_eq_one {δ : ℝ} (hδ : 0<δ) {z x : Plane} (hx : 2*δ≤dist x z) : corner δ z x=1 :=
  profile_far (by rw [scaled_norm hδ,le_div_iff₀ hδ]; exact hx)

theorem corner_rigid (δ : ℝ) (E : Plane ≃ᵃⁱ[ℝ] Plane) (z x : Plane) :
    corner δ (E z) (E x)=corner δ z x := by simp [corner,profile,norm_smul,←dist_eq_norm,E.dist_map]

theorem corner_derivative_bound : ∃ C : ℝ, 0≤C ∧ ∀ (δ : ℝ), 0<δ → ∀ z x : Plane, ‖fderiv ℝ (corner δ z) x‖≤C/δ := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Plane) 2).exists_bound_of_continuousOn (profile_smooth.continuous_fderiv (by simp)).continuousOn
  have hc : 0≤C := (norm_nonneg _).trans (hC 0 (mem_closedBall_self (by norm_num)))
  have hb (y : Plane) : ‖fderiv ℝ profile y‖≤C := by
    by_cases hy : y∈closedBall 0 2
    · exact hC y hy
    · have h₁ : profile=ᶠ[𝓝 y] fun _ => 1 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with w hw
        have ht : 2<‖w‖ := by simpa only [mem_compl_iff,mem_closedBall,dist_zero_right,not_le] using (hw : w∉closedBall 0 2)
        exact profile_far ht.le
      rw [h₁.fderiv_eq,(hasFDerivAt_const (1:ℝ) y).fderiv,norm_zero]; exact hc
  refine ⟨C,hc,fun δ hd z x => ?_⟩
  have hT : HasFDerivAt (fun y => δ⁻¹ • (y-z)) (δ⁻¹ • ContinuousLinearMap.id ℝ Plane) x := ((hasFDerivAt_id (𝕜:=ℝ) x).sub_const z).const_smul (δ⁻¹)
  have hf := ((profile_smooth.differentiable (by simp) _).hasFDerivAt.comp x hT).fderiv
  change ‖fderiv ℝ (profile ∘ fun y => δ⁻¹ • (y-z)) x‖ ≤ _
  rw [hf]
  have h := (fderiv ℝ profile (δ⁻¹ • (x-z))).opNorm_comp_le (δ⁻¹ • ContinuousLinearMap.id ℝ Plane)
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le),ContinuousLinearMap.norm_id,mul_one] at h
  exact h.trans ((div_eq_mul_inv C δ) ▸ mul_le_mul_of_nonneg_right (hb _) (inv_nonneg.mpr hd.le))

noncomputable def trim (P : Finset Plane) (δ : ℝ) (x : Plane) := ∏ z ∈ P, corner δ z x

theorem trim_smooth (P : Finset Plane) (δ : ℝ) : ContDiff ℝ ∞ (trim P δ) :=
  contDiff_prod (fun i _ => corner_smooth δ i)

theorem trim_bounds (P : Finset Plane) (δ : ℝ) (x : Plane) : trim P δ x∈Icc 0 1 :=
  ⟨Finset.prod_nonneg (fun i _ => (corner_bounds δ i x).1),
    Finset.prod_le_one (fun i _ => (corner_bounds δ i x).1) (fun i _ => (corner_bounds δ i x).2)⟩

theorem trim_zero {P : Finset Plane} {δ : ℝ} (hd : 0<δ) {z x : Plane} (hz : z∈P) (hx : dist x z≤δ) :
    trim P δ x=0 := Finset.prod_eq_zero hz (corner_eq_zero hd hx)

theorem trim_one {P : Finset Plane} {δ : ℝ} (hd : 0<δ) {x : Plane} (hx : ∀ z∈P, 2*δ≤dist x z) :
    trim P δ x=1 := Finset.prod_eq_one fun z hz => corner_eq_one hd (hx z hz)

theorem trim_derivative_bound (P : Finset Plane) : ∃ C : ℝ, 0≤C ∧ ∀ δ : ℝ, 0<δ → ∀ x : Plane,
    ‖fderiv ℝ (trim P δ) x‖≤C/δ := by
  classical
  obtain ⟨C,hC,h⟩ := corner_derivative_bound
  refine ⟨P.card*C,by positivity,fun δ hδ x => ?_⟩
  change ‖fderiv ℝ (fun y => ∏ z ∈ P, corner δ z y) x‖≤_
  rw [fderiv_finsetProd (fun i _ => (corner_smooth δ i).differentiable (by simp) x)]
  calc
    _ ≤ ∑ i ∈ P, ‖(∏ j ∈ P.erase i, corner δ j x) • fderiv ℝ (corner δ i) x‖ := norm_sum_le ..
    _ ≤ ∑ _i ∈ P, C/δ := by
      apply Finset.sum_le_sum
      intro i _
      have hb := trim_bounds (P.erase i) δ x
      rw [norm_smul]
      change ‖trim (P.erase i) δ x‖ * _ ≤ _
      rw [Real.norm_of_nonneg hb.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hb.2).trans (h δ hδ i x)
    _ = _ := by simp; ring

end BlaschkeLebesgue.CornerCutoffs

end

section

open Set Metric Filter Function MeasureTheory OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.Caps BlaschkeLebesgue.H2Endpoints BlaschkeLebesgue.CircularSectors

open BlaschkeLebesgue.CircleReflection BlaschkeLebesgue.CircleSpeeds

open BlaschkeLebesgue.HexagonCoefficients BlaschkeLebesgue.LocalDiskWork

open BlaschkeLebesgue.ArcPatches BlaschkeLebesgue.ReflectedBoundaryStress

open BlaschkeLebesgue.ArcIntersections BlaschkeLebesgue.CornerCutoffs

open scoped Topology ContDiff RealInnerProductSpace

namespace BlaschkeLebesgue.ArcTrimming

noncomputable def a (r : ℝ) (u : Fin 3 → Plane) (s : Side) := (1-r) • u s.val.1

noncomputable def b (r : ℝ) (u : Fin 3 → Plane) (s : Side) := (-r) • u s.val.2

noncomputable def m (r : ℝ) (u : Fin 3 → Plane) (s : Side) := arcMidpoint (a r u s) (b r u s) (sideCenter r u s)

noncomputable def three (r : ℝ) (u : Fin 3 → Plane) (s : Side) : Finset Plane := by
  classical
  exact {a r u s,b r u s,m r u s}

noncomputable def marked (r : ℝ) (u : Fin 3 → Plane) : Finset Plane := by
  classical
  exact Finset.univ.biUnion (three r u)

theorem endpoint_distances {r : ℝ} (hr : r∈Icc rLo rHi) {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) (s : Side) :
    dist (a r u s) (sideCenter r u s)=1 ∧ dist (b r u s) (sideCenter r u s)=1 := by
  have hf : ‖-u s.val.2‖=1 := by simp [hu.1]
  have hij : inner ℝ (u s.val.1) (-u s.val.2) = 1/2 := by rw [inner_neg_right,frame_inner hu s.property]; ring
  obtain ⟨ha,hb,_⟩ := arc_center_geometry hr.1 hr.2 (hu.1 s.val.1) hf hij
  exact ⟨ha,by simpa [b,sideCenter,neg_smul] using hb⟩

theorem three_in_arc {r : ℝ} (hr : r∈Icc rLo rHi) {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) (s : Side) :
    (three r u s : Set Plane) ⊆ sideArc r u s := by
  classical
  have h := endpoint_distances hr hu s
  rintro x hx
  change x∈three r u s at hx
  simp only [three,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · rw [sideArc_eq_spindle hr.1 hr.2 hu s]; exact ⟨fun _ ha _ => ha,h.1⟩
  · rw [sideArc_eq_spindle hr.1 hr.2 hu s]; exact ⟨fun _ _ hb => hb,h.2⟩
  · exact (side_midpoint hr.1 hr.2 hu s).1.1.1

theorem three_subset_marked (r : ℝ) (u : Fin 3 → Plane) (s : Side) : three r u s ⊆ marked r u := by
  classical
  intro z hz
  exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,hz⟩

theorem marked_frontier {r : ℝ} (hr : r∈Icc rLo rHi) {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) :
    (marked r u : Set Plane) ⊆ frontier (BlaschkeLebesgue.CircularHexagons.circularHexagon r u) := by
  classical
  intro x hx
  obtain ⟨s,_,hs⟩ := Finset.mem_biUnion.mp (show x∈marked r u from hx)
  rw [frontier_hexagon hr.1 hr.2 hu]
  exact mem_iUnion.mpr ⟨s,three_in_arc hr hu s hs⟩

theorem marked_on_arc {r : ℝ} (hr : r∈Icc rLo rHi) {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) (s : Side)
    {x : Plane} (hx : x∈marked r u) (hS : x∈sideArc r u s) : x∈three r u s := by
  classical
  by_contra hn
  have hh : x≠a r u s ∧ x≠b r u s ∧ x≠m r u s := by simpa [three] using hn
  obtain ⟨t,_,ht⟩ := Finset.mem_biUnion.mp hx
  have he := unique_arc hr hu hS (three_in_arc hr hu t ht) hh.1 hh.2.1
  exact hn (he ▸ ht)

theorem three_reflect (r : ℝ) (u : Fin 3 → Plane) (s : Side) (hr : r∈Icc rLo rHi) (hu : IsEquilateralFrame u) :
    (three r u s).map (sideReflection r u s).toEquiv.toEmbedding=three r u s := by
  classical
  have h := side_reflection hr.1 hr.2 hu s
  have hm : sideReflection r u s (m r u s)=m r u s := (side_midpoint hr.1 hr.2 hu s).2
  have ha : sideReflection r u s (a r u s)=b r u s := h.1
  have hb : sideReflection r u s (b r u s)=a r u s := h.2.1
  ext y
  simp [three,ha,hb,hm,or_left_comm]

theorem three_trim_reflect {r : ℝ} (hr : r∈Icc rLo rHi) {u : Fin 3→Plane} (hu : IsEquilateralFrame u)
    (s : Side) (δ : ℝ) (x : Plane) :
    trim (three r u s) δ (sideReflection r u s x)=trim (three r u s) δ x := by
  let E := sideReflection r u s
  change (∏ z ∈ three r u s, corner δ z (E x))=_
  conv_lhs => rw [←three_reflect r u s hr hu]
  simp only [Finset.prod_map,Equiv.toEmbedding_apply]
  exact Finset.prod_congr rfl fun z _ => corner_rigid δ E z x

theorem trim_near_arc {r : ℝ} (hr : r∈Icc rLo rHi) {u : Fin 3→Plane} (hu : IsEquilateralFrame u)
    (s : Side) : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ x ∈ sideArc r u s, trim (marked r u) δ =ᶠ[𝓝 x] trim (three r u s) δ := by
  classical
  let S := sideArc r u s
  let P := marked r u
  let Q := three r u s
  have hQ : Q⊆P := three_subset_marked ..
  have hK : IsCompact S := (isCompact_sphere (sideCenter r u s) 1).of_isClosed_subset
    (sideArc_closed hr hu s) (fun _ hx => hx.2)
  have he (z : Plane) (hz : z∈P\Q) : ∀ᶠ δ : ℝ in 𝓝 0, ∀ x∈S, 2*δ<dist x z := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    have hn : x≠z := fun h => (Finset.mem_sdiff.mp hz).2 (marked_on_arc hr hu s (Finset.mem_sdiff.mp hz).1 (h ▸ hx))
    exact ((show Continuous (fun y : ℝ×Plane => 2*y.1) by fun_prop).continuousAt.eventually_lt
      (show Continuous (fun y : ℝ×Plane => dist y.2 z) by fun_prop).continuousAt (by simpa using dist_pos.mpr hn))
  have hf : ∀ᶠ δ : ℝ in 𝓝 0, ∀ z ∈ P\Q, ∀ x∈S, 2*δ<dist x z := by simpa only [Finset.eventually_all] using he
  filter_upwards [hf.filter_mono (nhdsWithin_le_nhds (s:=Ioi 0)),self_mem_nhdsWithin] with δ hδ hd
  intro x hx
  have hN : ∀ᶠ y in 𝓝 x, ∀ z ∈ P\Q, 2*δ<dist y z := by
    rw [Finset.eventually_all]
    intro z hz
    exact (continuous_id.dist continuous_const).continuousAt.eventually_const_lt (hδ z hz x hx)
  filter_upwards [hN] with y hy
  change (∏ z ∈ P, corner δ z y) = ∏ z ∈ Q, corner δ z y
  exact (Finset.prod_subset hQ (fun z hz hn => corner_eq_one hd (hy z (Finset.mem_sdiff.mpr ⟨hz,hn⟩)).le)).symm

theorem tie_is_midpoint {r : ℝ} (hr : r∈Icc rLo rHi) {u : Fin 3→Plane} (hu : IsEquilateralFrame u)
    (s : Side) {x : Plane} (hx : x ∈ sideArc r u s) (ht : dist x (a r u s)=dist x (b r u s)) :
    x=m r u s := by
  let A := a r u s
  let B := b r u s
  let c := sideCenter r u s
  let P := (A-c)+(B-c)
  have hab : A≠B := by
    intro he
    have h := congrArg (inner ℝ (u s.val.1)) he
    change ⟪u s.val.1,(1-r) • u s.val.1⟫=⟪u s.val.1,(-r) • u s.val.2⟫ at h
    rw [real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu.1,frame_inner hu s.property] at h
    have hi := hr.2; change r≤1/2 at hi
    linarith
  have hsmall : dist A B<2 := by
    have h := dist_triangle A 0 B
    have hp := minRadius_pos.trans_le hr.1
    have hi := hr.2; change r≤1/2 at hi
    have hp' : 0≤1-r := by linarith
    simp only [A,B,a,b,dist_zero_right,dist_zero_left,norm_smul,Real.norm_eq_abs,abs_neg,
      abs_of_nonneg hp.le,abs_of_nonneg hp',hu.1,mul_one] at h
    change dist A B ≤ 1-r+r at h
    linarith
  have hd := endpoint_distances hr hu s
  have unique {y : Plane} (hy : y∈sideArc r u s) (he : dist y A=dist y B) : y-c=‖P‖⁻¹ • P := by
    rw [sideArc_eq_spindle hr.1 hr.2 hu s] at hy
    obtain ⟨l,t,hl,_,h1,h2⟩ := paired_arc_normals hd.1 hd.2 (dist_pos.mpr hab) hsmall hy.1 hy.2 he.ge
    have hfix := bisect_fixed he
    change y-c=l • P+t • ((B-c)-(A-c)) at h1
    change bisect A B y-c=l • P-t • ((B-c)-(A-c)) at h2
    rw [hfix] at h2
    have h0 : t • ((B-c)-(A-c))=0 := by
      have heq := h1.symm.trans h2
      rw [sub_eq_add_neg (l • P),add_right_inj] at heq
      have hz : (2:ℝ) • (t • ((B-c)-(A-c)))=0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp heq
      exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
    rw [h0,add_zero] at h1
    have hunit : ‖y-c‖=1 := hy.2
    rw [h1,norm_smul_of_nonneg hl] at hunit
    have heq : l=‖P‖⁻¹ := eq_inv_of_mul_eq_one_left hunit
    exact heq ▸ h1
  have hm := (side_midpoint hr.1 hr.2 hu s).1
  apply sub_left_injective (b:=c)
  exact (unique hx ht).trans (unique hm.1.1 (le_antisymm hm.1.2 hm.2.2)).symm

end BlaschkeLebesgue.ArcTrimming

end

section

open Set Metric Filter Function MeasureTheory OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.Caps BlaschkeLebesgue.CircularSectors BlaschkeLebesgue.CircularHexagons

open BlaschkeLebesgue.CircleReflection BlaschkeLebesgue.CircleRadii

open BlaschkeLebesgue.HexagonCoefficients BlaschkeLebesgue.LocalDiskWork

open BlaschkeLebesgue.ArcPatches BlaschkeLebesgue.ReflectedBoundaryStress

open BlaschkeLebesgue.ArcIntersections BlaschkeLebesgue.CornerCutoffs BlaschkeLebesgue.ArcTrimming

open scoped Topology ContDiff

namespace BlaschkeLebesgue.BoundaryPartition

theorem smooth_cut {S U : Set Plane} (hS : IsCompact S) (hU : IsOpen U) (hs : S⊆U) :
    ∃ χ : Plane→ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ⊆U ∧
      (∀ x, χ x∈Icc 0 1) ∧ ∀ x∈S, χ=ᶠ[𝓝 x] fun _ => 1 := by
  rcases S.eq_empty_or_nonempty with rfl|hne
  · exact ⟨0,contDiff_const,HasCompactSupport.zero,by simp,by simp,by simp⟩
  obtain ⟨δ,hδ,hd⟩ := hS.exists_cthickening_subset_open hU hs
  obtain ⟨ζ,hsζ,hζ,hrζ⟩ := (isOpen_thickening (E:=S) (δ:=δ)).exists_contDiff_support_eq (n:=⊤)
  have hpos x (hx : x∈S) : 0<ζ x := by
    have hv : x∈support ζ := hsζ ▸ self_subset_thickening hδ S hx
    exact (hrζ (mem_range_self x)).1.lt_of_ne (Ne.symm hv)
  obtain ⟨x₀,h₀,hmin⟩ := hS.exists_isMinOn hne hζ.continuous.continuousOn
  let f := fun x => Real.smoothTransition (2*ζ x/ζ x₀)
  have hsub : tsupport f⊆cthickening δ S := by
    apply closure_minimal _ isClosed_cthickening
    intro x hx
    apply thickening_subset_cthickening
    rw [←hsζ]
    exact fun he => hx (by simp [f,show ζ x=0 from he])
  refine ⟨f,Real.smoothTransition.contDiff.comp ((contDiff_const.mul hζ).div_const _),
    (hS.cthickening (r:=δ)).of_isClosed_subset (isClosed_tsupport _) hsub,hsub.trans hd,
    fun x => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,?_⟩
  intro x hx
  have hp := hpos x₀ h₀
  have hm : ζ x₀≤ζ x := hmin hx
  have hlt : 1<2*ζ x/ζ x₀ := (lt_div_iff₀ hp).mpr (by linarith)
  filter_upwards [((continuous_const.mul hζ.continuous).div_const (ζ x₀)).continuousAt.eventually_const_lt hlt] with y hy
  exact Real.smoothTransition.one_of_one_le hy.le

def innerOpen (r : ℝ) (u : Fin 3→Plane) (s : Side) : Set Plane :=
  patch r u s ∩ {x | dist x (b r u s)<dist x (a r u s)} ∩
    {x | x≠0 ∧ x≠sideReflection r u s 0 ∧ x≠sideCenter r u s}

theorem innerOpen_open (r : ℝ) (u : Fin 3→Plane) (s : Side) : IsOpen (innerOpen r u s) :=
  ((patch_open ..).inter (isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const))).inter
    (isOpen_ne.inter (isOpen_ne.inter isOpen_ne))

theorem arc_half_open {r : ℝ} (hr : r∈Icc rLo rHi) {u : Fin 3→Plane} (hu : IsEquilateralFrame u)
    (s : Side) {x : Plane} (hx : x∈sideArc r u s) (hm : x∉three r u s)
    (hd : dist x (b r u s)≤dist x (a r u s)) : x∈innerOpen r u s := by
  classical
  let E := sideReflection r u s
  let c := sideCenter r u s
  have h0 : dist (0:Plane) c<1 := (side_sector hr.1 hr.2 hu s).1
  have hEx : dist (E 0) c=dist (0:Plane) c := by
    conv_lhs => arg 2; rw [←(show E c=c from (side_reflection hr.1 hr.2 hu s).2.2.2.1)]
    exact E.dist_map ..
  have hxc : dist x c=1 := hx.2
  have hh : x≠a r u s ∧ x≠b r u s ∧ x≠m r u s := by simpa [three] using hm
  refine ⟨⟨open_arc_in_patch hr hu s hx hh.1 hh.2.1,lt_of_le_of_ne hd (fun he => hh.2.2 (tie_is_midpoint hr hu s hx he.symm))⟩,
    (fun he => ?_), (fun he => ?_), (fun he => ?_)⟩
  · rw [he] at hxc; linarith
  · change x=E 0 at he
    rw [he,hEx] at hxc; linarith
  · change x=c at he; simp [he] at hxc

private theorem local_weights {r δ : ℝ} (hr : r∈Icc rLo rHi) (hδ : 0<δ) {u : Fin 3→Plane} (hu : IsEquilateralFrame u)
    (s : Side) : ∃ χ : Plane→ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ⊆innerOpen r u s ∧
      (∀ x, 0≤χ x) ∧ ∀ x∈sideArc r u s,
      (fun y => χ y+χ (sideReflection r u s y))=ᶠ[𝓝 x] trim (three r u s) δ := by
  classical
  let E := sideReflection r u s
  let S := sideArc r u s
  let Q := three r u s
  let f := trim Q δ
  let keep := {x | ∀ z ∈ Q, δ≤dist x z}
  let H := {x | dist x (b r u s) ≤ dist x (a r u s)}
  let B := S ∩ H ∩ keep
  have hKs : IsCompact S := (isCompact_sphere (sideCenter r u s) 1).of_isClosed_subset
    (sideArc_closed hr hu s) (fun _ hx => hx.2)
  have hkeep : keep=⋂ z ∈ Q, {x : Plane | δ ≤ dist x z} := by ext; simp [keep]
  have hK : IsCompact B := (hKs.inter_right (isClosed_le (continuous_id.dist continuous_const)
    (continuous_id.dist continuous_const))).inter_right
    (hkeep ▸ isClosed_biInter fun z _ => isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hBO : B⊆innerOpen r u s := by
    intro x hx
    exact arc_half_open hr hu s hx.1.1 (fun hz => by simpa using (hδ.trans_le (hx.2 x hz))) hx.1.2
  obtain ⟨w,hw,hc,hs,hpos,h1⟩ := smooth_cut hK (innerOpen_open ..) hBO
  let χ := fun x => w x*f x
  have hχ : tsupport χ⊆tsupport w := closure_mono (Function.support_mul_subset_left ..)
  have href (x : Plane) : f (E x)=f x := three_trim_reflect hr hu s δ x
  have hrfl (x : Plane) : E (E x)=x := bisect_involutive ..
  have hswap := side_reflection hr.1 hr.2 hu s
  have hES : E '' S=S := hswap.2.2.2.2.1
  have hdist (x : Plane) : dist (E x) (b r u s)=dist x (a r u s) ∧ dist (E x) (a r u s)=dist x (b r u s) := by
    exact ⟨(show E (a r u s)=b r u s from hswap.1) ▸ E.dist_map x _,
      (show E (b r u s)=a r u s from hswap.2.1) ▸ E.dist_map x _⟩
  have hb (x : Plane) (hx : x∈B) : (fun y => w y+w (E y))=ᶠ[𝓝 x] fun _ => 1 := by
    have hn : E x∉tsupport w := by
      intro hn
      have hi := (hs hn).1.2
      change dist (E x) (b r u s)<dist (E x) (a r u s) at hi
      rw [(hdist x).1,(hdist x).2] at hi; exact hi.not_ge hx.1.2
    have hz : w=ᶠ[𝓝 (E x)] fun _ => 0 := mem_of_superset ((isClosed_tsupport w).isOpen_compl.mem_nhds hn) fun _ hy => image_eq_zero_of_notMem_tsupport hy
    filter_upwards [h1 x hx,hz.comp_tendsto (E.continuous.continuousAt.tendsto)] with y hy hy'
    change w (E y)=0 at hy'
    simp [hy,hy']
  refine ⟨χ,hw.mul (trim_smooth Q δ),hc.mul_right,hχ.trans hs,fun y => mul_nonneg (hpos y).1 (trim_bounds Q δ y).1,?_⟩
  intro x hx
  by_cases hk : x∈keep
  · have hgood : (fun y => w y+w (E y))=ᶠ[𝓝 x] fun _ => 1 := by
      by_cases hd : x∈H
      · exact hb x ⟨⟨hx,hd⟩,hk⟩
      · have hEx : E x∈B := by
          refine ⟨⟨hES ▸ mem_image_of_mem E hx,?_⟩,?_⟩
          · change dist (E x) _≤dist (E x) _; rw [(hdist x).1,(hdist x).2]; exact le_of_not_ge hd
          · intro z hz
            have hzp : E z ∈ Q := by
              change E z∈three r u s
              rw [←(three_reflect r u s hr hu)]; exact Finset.mem_map_of_mem _ hz
            simpa only [←E.dist_map x (E z),hrfl] using hk (E z) hzp
        filter_upwards [(hb (E x) hEx).comp_tendsto E.continuous.continuousAt.tendsto] with y hy
        change w (E y)+w (E (E y))=1 at hy
        rw [hrfl,add_comm] at hy
        exact hy
    filter_upwards [hgood] with y hy
    change w y*f y+w (E y)*f (E y)=f y
    rw [href,←add_mul,show w y+w (E y)=1 from hy,one_mul]
  · obtain ⟨z,hz,hn⟩ : ∃ z∈Q, dist x z<δ := by simpa [keep,Set.mem_ofPred_eq,not_forall] using hk
    filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually_lt_const hn] with y hy
    change w y*f y+w (E y)*f (E y)=f y
    rw [href,show f y=0 from trim_zero hδ hz hy.le]; ring

theorem frontier_partition {r : ℝ} (hr : r∈Icc rLo rHi) {u : Fin 3→Plane} (hu : IsEquilateralFrame u) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ χ : Side→Plane→ℝ,
      (∀ s, ContDiff ℝ ∞ (χ s) ∧ HasCompactSupport (χ s) ∧ tsupport (χ s)⊆innerOpen r u s ∧
        ∀ x, 0≤χ s x) ∧
      ∀ x∈frontier (circularHexagon r u),
        (fun y => ∑ s : Side, (χ s y + χ s (sideReflection r u s y))) =ᶠ[𝓝 x] trim (marked r u) δ := by
  classical
  have hh : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ s : Side, ∀ x∈sideArc r u s,
      trim (marked r u) δ=ᶠ[𝓝 x] trim (three r u s) δ :=
    Filter.eventually_all.mpr (fun s => trim_near_arc hr hu s)
  have hhi : r<1 := by have := hr.2; dsimp [rHi] at this; linarith
  have hcone := wedge_eq_sideCone (minRadius_pos.trans_le hr.1) hhi u
  filter_upwards [hh,self_mem_nhdsWithin] with δ hδ hd
  choose χ hc hk hs hp he using (fun s => local_weights hr hd hu s)
  refine ⟨χ,fun s => ⟨hc s,hk s,hs s,hp s⟩,?_⟩
  intro x hx
  rw [frontier_hexagon hr.1 hr.2 hu] at hx
  obtain ⟨t,ht⟩ := mem_iUnion.mp hx
  have hvan (s : Side) (hne : s≠t) : (fun y => χ s y+χ s (sideReflection r u s y))=ᶠ[𝓝 x] fun _ => 0 := by
    let E := sideReflection r u s
    have hn : x∉patch r u s := by
      intro h
      have hi := h.1
      rw [hcone] at hi
      exact hne (unique_cone hu hi ((hcone t) ▸ ht.1))
    have hψ : tsupport (χ s) ⊆ patch r u s := fun y hy => (hs s hy).1.1
    have hz (y : Plane) (hy : y∉patch r u s) : χ s=ᶠ[𝓝 y] fun _ => 0 :=
      mem_of_superset ((isClosed_tsupport _).isOpen_compl.mem_nhds (mt (fun h => hψ h) hy))
        fun _ h => image_eq_zero_of_notMem_tsupport h
    filter_upwards [hz x hn,(hz (E x) (mt reflected_patch.mp hn)).comp_tendsto E.continuous.continuousAt.tendsto] with y hy hE
    change χ s (E y)=0 at hE
    change χ s y+χ s (E y)=0
    rw [hy,hE,add_zero]
  have hz : ∀ᶠ y in 𝓝 x, ∀ s : Side, s≠t → χ s y+χ s (sideReflection r u s y)=0 := by
    apply Filter.eventually_all.mpr
    intro s
    by_cases hh : s=t
    · simp [hh]
    · filter_upwards [hvan s hh] with y hy _ using hy
  filter_upwards [hz,he t x ht,(hδ t x ht).symm] with y hy hχ ht'
  rw [Finset.sum_eq_single t (fun s _ hne => hy s hne) (by simp)]
  exact hχ.trans ht'

end BlaschkeLebesgue.BoundaryPartition

end

section

open Set Function Filter MeasureTheory Topology

open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244 BlaschkeLebesgue.GroundStateConvexity

namespace BlaschkeLebesgue.ShapeVariation

namespace StressWork

abbrev Operator := Plane→L[ℝ]Plane

abbrev Covector := Plane→L[ℝ]ℝ

noncomputable def traceMap : Operator→L[ℝ]ℝ :=
  ((LinearMap.trace ℝ Plane).comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap

noncomputable def principal (p : ℝ) (g : Covector) : Operator→ₗ[ℝ]ℝ where
  toFun A := traceMap A*‖g‖^p-p*‖g‖^(p-2)*g (A ((InnerProductSpace.toDual ℝ Plane).symm g))
  map_add' A B := by simp only [map_add,add_apply]; ring
  map_smul' s A := by simp only [map_smul,smul_apply,smul_eq_mul,RingHom.id_apply]; ring

noncomputable def potential (p u : ℝ) : Operator→ₗ[ℝ]ℝ := |u|^p • traceMap.toLinearMap

noncomputable def density (p lam u : ℝ) (g : Covector) : Operator→ₗ[ℝ]ℝ :=
  principal p g-lam • potential p u

noncomputable def coeff (p lam : ℝ) : ℝ := ‖traceMap‖+p+|lam| *‖traceMap‖

theorem coeff_nonneg {p : ℝ} (hp : 0≤p) (lam : ℝ) : 0≤coeff p lam := by unfold coeff; positivity

private theorem contraction_bound {p : ℝ} (hp : 0<p) (g : Covector) (A : Operator) :
    ‖p*‖g‖^(p-2)*g (A ((InnerProductSpace.toDual ℝ Plane).symm g))‖ ≤ p*‖g‖^p*‖A‖ := by
  by_cases h0 : g=0
  · simp [h0,Real.zero_rpow hp.ne']
  have h := (g.le_opNorm (A ((InnerProductSpace.toDual ℝ Plane).symm g))).trans
    (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg g))
  rw [LinearIsometryEquiv.norm_map] at h
  have hpow : ‖g‖^(p-2)*‖g‖^2=‖g‖^p := by
    rw [←Real.rpow_add_natCast (norm_ne_zero_iff.mpr h0),Nat.cast_ofNat,sub_add_cancel]
  rw [norm_mul,Real.norm_of_nonneg (mul_nonneg hp.le (Real.rpow_nonneg (norm_nonneg _) _))]
  calc
    _ ≤ (p*‖g‖^(p-2))*(‖g‖*(‖A‖*‖g‖)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [←hpow]; ring

theorem principal_bound {p : ℝ} (hp : 0<p) (g : Covector) (A : Operator) :
    ‖principal p g A‖ ≤ (‖traceMap‖+p)*‖g‖^p*‖A‖ := by
  apply (norm_sub_le _ _).trans
  have h0 := contraction_bound hp g A
  rw [norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg g) p)]
  calc
    _ ≤ (‖traceMap‖*‖A‖)*‖g‖^p+p*‖g‖^p*‖A‖ := add_le_add
      (mul_le_mul_of_nonneg_right (traceMap.le_opNorm A) (Real.rpow_nonneg (norm_nonneg _) _)) h0
    _ = _ := by ring

theorem potential_bound (p u : ℝ) (A : Operator) :
    ‖potential p u A‖ ≤ ‖traceMap‖*|u|^p*‖A‖ := by
  change ‖|u|^p*traceMap A‖≤_
  rw [norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  calc _ ≤ |u|^p*(‖traceMap‖*‖A‖) := mul_le_mul_of_nonneg_left (traceMap.le_opNorm A) (Real.rpow_nonneg (abs_nonneg _) _)
       _ = _ := by ring

theorem density_bound {p : ℝ} (hp : 0<p) (lam u : ℝ) (g : Covector) (A : Operator) :
    ‖density p lam u g A‖ ≤ coeff p lam*(‖g‖^p+|u|^p)*‖A‖ := by
  change ‖principal p g A-lam*potential p u A‖≤_
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Real.norm_eq_abs lam]
  apply (add_le_add (principal_bound hp _ _) (mul_le_mul_of_nonneg_left (potential_bound p u A) (abs_nonneg _))).trans
  have h : (‖traceMap‖+p)*‖g‖^p+|lam| *‖traceMap‖*|u|^p ≤ coeff p lam*(‖g‖^p+|u|^p) := by
    unfold coeff
    nlinarith only [mul_nonneg (add_nonneg (norm_nonneg traceMap) hp.le) (Real.rpow_nonneg (abs_nonneg u) p),
      mul_nonneg (mul_nonneg (abs_nonneg lam) (norm_nonneg traceMap)) (Real.rpow_nonneg (norm_nonneg g) p)]
  simpa only [add_mul,mul_assoc] using mul_le_mul_of_nonneg_right h (norm_nonneg A)

theorem measurable_principal {G : Plane → Covector} (hg : Measurable G) {A : Plane→Operator} (hA : Measurable A) (p : ℝ) :
    Measurable (fun x => principal p (G x) (A x)) := by
  change Measurable (fun x => traceMap (A x)*‖G x‖^p-p*‖G x‖^(p-2)*G x (A x ((InnerProductSpace.toDual ℝ Plane).symm (G x))))
  have hT := traceMap.continuous.measurable.comp hA
  have hR := (InnerProductSpace.toDual ℝ Plane).symm.continuous.measurable.comp hg
  have hZ := (continuous_fst.clm_apply continuous_snd).measurable.comp (hA.prodMk hR)
  have hQ := (continuous_fst.clm_apply continuous_snd).measurable.comp (hg.prodMk hZ)
  exact (hT.mul (hg.norm.pow_const p)).sub ((measurable_const.mul (hg.norm.pow_const (p-2))).mul hQ)

theorem measurable_potential {u : Plane→ℝ} (hu : Measurable u) {A : Plane→Operator} (hA : Measurable A) (p : ℝ) :
    Measurable (fun x => potential p (u x) (A x)) :=
  (hu.abs.pow_const _).mul (traceMap.continuous.measurable.comp hA)

structure Bounded (A : Plane→Operator) : Prop where
  meas : Measurable A
  bound : ∃ c : ℝ, 0≤c ∧ ∀ᵐ x,‖A x‖≤c

theorem Bounded.add {A B : Plane→Operator} (hA : Bounded A) (hB : Bounded B) : Bounded (A+B) := by
  obtain ⟨a,ha,h⟩ := hA.bound
  obtain ⟨b,hb,h'⟩ := hB.bound
  exact ⟨hA.meas.add hB.meas,a+b,add_nonneg ha hb,h.and h' |>.mono fun _ hx => (norm_add_le ..).trans (add_le_add hx.1 hx.2)⟩

theorem Bounded.neg {A : Plane→Operator} (hA : Bounded A) : Bounded (-A) := by
  obtain ⟨a,ha,h⟩ := hA.bound
  exact ⟨hA.meas.neg,a,ha,h.mono fun x hx => by simpa only [Pi.neg_apply,norm_neg] using hx⟩

theorem Bounded.smooth {Z : Plane→Plane} (hZ : ContDiff ℝ ∞ Z) (hc : HasCompactSupport Z) : Bounded (fderiv ℝ Z) := by
  obtain ⟨B,hB⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hZ.continuous_fderiv (by simp))
  exact ⟨measurable_fderiv ℝ Z,B,(norm_nonneg _).trans (hB 0),.of_forall hB⟩

variable {p : ℝ} {u : Plane→ℝ} {G : Plane → Covector}

theorem principal_integrable (hp : 0<p) (hg : Measurable G) (hm : MemLp G (ENNReal.ofReal p) volume)
    {A : Plane→Operator} (hA : Bounded A) : Integrable (fun x => principal p (G x) (A x)) := by
  obtain ⟨c,hc,h⟩ := hA.bound
  apply ((energy_integrable hp hm).const_mul ((‖traceMap‖+p)*c)).mono' (measurable_principal hg hA.meas p).aestronglyMeasurable
  filter_upwards [h] with x hx
  apply (principal_bound hp _ _).trans
  calc _ ≤ (‖traceMap‖+p)*‖G x‖^p*c := mul_le_mul_of_nonneg_left hx (by positivity)
       _ = _ := by ring

theorem potential_integrable (hp : 0<p) (hu : Measurable u) (hm : MemLp u (ENNReal.ofReal p) volume)
    {A : Plane→Operator} (hA : Bounded A) : Integrable (fun x => potential p (u x) (A x)) := by
  obtain ⟨c,hc,h⟩ := hA.bound
  have hi := (energy_integrable hp hm).const_mul (‖traceMap‖*c)
  simp only [Real.norm_eq_abs] at hi
  apply hi.mono' (measurable_potential hu hA.meas p).aestronglyMeasurable
  filter_upwards [h] with x hx
  apply (potential_bound _ _ _).trans
  calc _ ≤ ‖traceMap‖*|u x|^p*c := mul_le_mul_of_nonneg_left hx (by positivity)
       _ = _ := by ring

theorem integral_density (hp : 0<p) (lam : ℝ) (hu : Measurable u) (hg : Measurable G)
    (hm : MemLp u (ENNReal.ofReal p) volume) (hgm : MemLp G (ENNReal.ofReal p) volume)
    {A : Plane→Operator} (hA : Bounded A) :
    stressWork p lam u G A = ∫ x, density p lam (u x) (G x) (A x) := by
  have hE := principal_integrable hp hg hgm hA
  have hM := potential_integrable hp hu hm hA
  change _=∫ x, principal p (G x) (A x)-lam*potential p (u x) (A x)
  rw [integral_sub hE (hM.const_mul _),integral_const_mul]
  have hpot (x : Plane) : potential p (u x) (A x)=LinearMap.trace ℝ Plane (A x).toLinearMap*|u x|^p :=
    mul_comm _ _
  simp only [hpot,stressWork]
  rfl

theorem integrable_density (hp : 0<p) (lam : ℝ) (hu : Measurable u) (hg : Measurable G)
    (hm : MemLp u (ENNReal.ofReal p) volume) (hgm : MemLp G (ENNReal.ofReal p) volume)
    {A : Plane→Operator} (hA : Bounded A) : Integrable (fun x => density p lam (u x) (G x) (A x)) :=
  (principal_integrable hp hg hgm hA).sub ((potential_integrable hp hu hm hA).const_mul _)

theorem add (hp : 0<p) (lam : ℝ) (hu : Measurable u) (hg : Measurable G)
    (hm : MemLp u (ENNReal.ofReal p) volume) (hgm : MemLp G (ENNReal.ofReal p) volume)
    {A B : Plane→Operator} (hA : Bounded A) (hB : Bounded B) :
    stressWork p lam u G (A+B)=stressWork p lam u G A+stressWork p lam u G B := by
  rw [integral_density hp lam hu hg hm hgm (hA.add hB),integral_density hp lam hu hg hm hgm hA,
    integral_density hp lam hu hg hm hgm hB,←integral_add (integrable_density hp lam hu hg hm hgm hA)
      (integrable_density hp lam hu hg hm hgm hB)]
  simp only [Pi.add_apply,map_add]

theorem neg (hp : 0<p) (lam : ℝ) (hu : Measurable u) (hg : Measurable G)
    (hm : MemLp u (ENNReal.ofReal p) volume) (hgm : MemLp G (ENNReal.ofReal p) volume)
    {A : Plane→Operator} (hA : Bounded A) :
    stressWork p lam u G (-A)= -stressWork p lam u G A := by
  rw [integral_density hp lam hu hg hm hgm hA.neg,integral_density hp lam hu hg hm hgm hA,←integral_neg]
  simp only [Pi.neg_apply,map_neg]

theorem bounded_zero : Bounded (0 : Plane→Operator) :=
  ⟨measurable_const,0,le_rfl,.of_forall fun _ => by simp⟩

theorem zero (p lam : ℝ) (u : Plane→ℝ) (G : Plane → Covector) : stressWork p lam u G 0=0 := by
  simp [stressWork]

theorem congr_ae (p lam : ℝ) (u : Plane→ℝ) (G : Plane → Covector) {A B : Plane→Operator} (he : A=ᵐ[volume]B) :
    stressWork p lam u G A=stressWork p lam u G B := by
  unfold stressWork
  apply congrArg₂ (fun a b : ℝ => a-lam*b)
  · exact integral_congr_ae (he.mono fun _ hx => by simp only [hx])
  · exact integral_congr_ae (he.mono fun _ hx => by simp only [hx])

theorem Bounded.sum {ι : Type*} (s : Finset ι) {A : ι→Plane→Operator} (h : ∀ i∈s, Bounded (A i)) :
    Bounded (∑ i∈s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_zero
  | @insert a s ha ih => rw [Finset.sum_insert ha]; exact (h a (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem sum {ι : Type*} (s : Finset ι) (hp : 0<p) (lam : ℝ) (hu : Measurable u) (hg : Measurable G)
    (hm : MemLp u (ENNReal.ofReal p) volume) (hgm : MemLp G (ENNReal.ofReal p) volume)
    {A : ι→Plane→Operator} (h : ∀ i∈s, Bounded (A i)) :
    stressWork p lam u G (∑ i ∈ s, A i) = ∑ i ∈ s, stressWork p lam u G (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero]
  | @insert a s ha ih =>
    have hs i (hi : i∈s) := h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha,Finset.sum_insert ha,add hp lam hu hg hm hgm (h a (Finset.mem_insert_self ..))
      (Bounded.sum s hs),ih hs]

end StressWork

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Metric Filter Function MeasureTheory

open scoped Topology ContDiff ENNReal

open OMA.S_arxiv_2011_07244 BlaschkeLebesgue.MixedBoundaryTests BlaschkeLebesgue.ShapeVariation

open BlaschkeLebesgue.HexagonStressTensor BlaschkeLebesgue.AmbientCoefficients

open BlaschkeLebesgue.CircularSectors BlaschkeLebesgue.CircularHexagons BlaschkeLebesgue.HexagonCoefficients

open BlaschkeLebesgue.ReflectedBoundaryStress BlaschkeLebesgue.ComparisonCells BlaschkeLebesgue.Caps

open BlaschkeLebesgue.BoundaryPartition BlaschkeLebesgue.CornerCutoffs BlaschkeLebesgue.ArcTrimming

namespace BlaschkeLebesgue.ArcWorkComparison

theorem velocity_compact (F : SmoothMotion) : HasCompactSupport F.initialVelocity := by
  apply F.isCompact.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ F.isCompact.isClosed
  intro x hx
  by_contra hn
  have he : (fun t => F.map (t,x))=fun _ => x := funext fun t => F.fixed t x hn
  have h := (time_derivative (F.smooth.contDiffAt (x := (0,x)))).deriv
  change deriv (fun t => F.map (t,x)) 0=F.initialVelocity x at h
  rw [he,deriv_const] at h
  exact hx h.symm

theorem paired_field_work {r d p : ℝ} (hr : r∈Ioo rLo rHi) (hd : 0<d)
    {a : Fin 3 → Plane} (ha : IsEquilateralFrame a) (s : Side) (hp : 1<p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hum : Measurable u) (hG : Measurable G) (hpos : ∀ᵐ x, 0≤u x)
    (hz : ZeroTraceTrial (circularHexagon r a) p u G)
    (hmin : signedEnergy p (firstEigenvalue (circularHexagon r a) p) u G=0)
    (hord : ∀ᵐ x, x∈BlaschkeLebesgue.LocalDiskWork.patch r a s → dist x ((-r) • a s.val.2)≤dist x ((1-r) • a s.val.1) →
      u (sideReflection r a s x)≤u x)
    {χ : Plane → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχn : ∀ x, 0≤χ x) (hs : tsupport χ⊆innerOpen r a s) :
    let W := fun x => (χ x+χ (sideReflection r a s x)) • velocity hr d ha x
    ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧
      stressWork p (firstEigenvalue (circularHexagon r a) p) u G (fderiv ℝ W)≤0 := by
  obtain ⟨B,A,R,S,hval,hwork⟩ := paired_work_bound hr hd ha s hp hum hpos hz hmin hord hχ hχc hχn
    (hs.trans inter_subset_left) (fun h => (hs h).2.1 rfl) (fun h => (hs h).2.2.1 rfl) (fun h => (hs h).2.2.2 rfl)
  let W := fun x => (χ x+χ (sideReflection r a s x)) • velocity hr d ha x
  have he : W = S.initialVelocity+B.initialVelocity-A.initialVelocity+R.initialVelocity := funext hval
  have hsmooth (F : SmoothMotion) := motion_velocity_smooth F
  have hc (F : SmoothMotion) := velocity_compact F
  have hsm : ContDiff ℝ ∞ W := he ▸ (((hsmooth S).add (hsmooth B)).sub (hsmooth A)).add (hsmooth R)
  have hcp : HasCompactSupport W := he ▸ (((hc S).add (hc B)).sub (hc A)).add (hc R)
  refine ⟨hsm,hcp,?_⟩
  let D (F : SmoothMotion) := fderiv ℝ F.initialVelocity
  have hD (F : SmoothMotion) : StressWork.Bounded (D F) := StressWork.Bounded.smooth (hsmooth F) (hc F)
  have hf (F : SmoothMotion) (x : Plane) := ((hsmooth F).differentiable (by simp) x).hasFDerivAt
  have hw : fderiv ℝ W = D S+D B+(-D A)+D R := by
    funext x
    rw [he]; simpa only [sub_eq_add_neg,D,Pi.add_apply,Pi.neg_apply] using ((((hf S x).add (hf B x)).sub (hf A x)).add (hf R x)).fderiv
  change stressWork p _ u G (fderiv ℝ W)≤0
  rw [hw]
  have hAdd {I J : Plane→StressWork.Operator} (hI : StressWork.Bounded I) (hJ : StressWork.Bounded J) :=
    StressWork.add (zero_lt_one.trans hp) (firstEigenvalue (circularHexagon r a) p) hum hG hz.1 hz.2.1 hI hJ
  rw [hAdd (((hD S).add (hD B)).add (hD A).neg) (hD R),hAdd ((hD S).add (hD B)) (hD A).neg,
      hAdd (hD S) (hD B),StressWork.neg (zero_lt_one.trans hp) _ hum hG hz.1 hz.2.1 (hD A)]
  exact (by simpa only [D,sub_eq_add_neg] using hwork)

theorem exists_work_partition {r d p : ℝ} (hr : r∈Ioo rLo rHi) (hd : 0<d)
    {a : Fin 3 → Plane} (ha : IsEquilateralFrame a) (hp : 1<p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hum : Measurable u) (hG : Measurable G) (hpos : ∀ᵐ x, 0≤u x)
    (hz : ZeroTraceTrial (circularHexagon r a) p u G)
    (hmin : signedEnergy p (firstEigenvalue (circularHexagon r a) p) u G=0)
    (hord : ∀ s : Side, ∀ᵐ x, x∈BlaschkeLebesgue.LocalDiskWork.patch r a s →
      dist x ((-r) • a s.val.2)≤dist x ((1-r) • a s.val.1) → u (sideReflection r a s x)≤u x) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ W : Side→Plane→Plane,
      (∀ s, ContDiff ℝ ∞ (W s) ∧ HasCompactSupport (W s) ∧
        stressWork p (firstEigenvalue (circularHexagon r a) p) u G (fderiv ℝ (W s))≤0) ∧
      ∀ x∈frontier (circularHexagon r a), (fun y => ∑ s : Side, W s y) =ᶠ[𝓝 x]
        fun y => trim (marked r a) δ y • velocity hr d ha y := by
  filter_upwards [frontier_partition ⟨hr.1.le,hr.2.le⟩ ha] with δ ⟨χ,hχ,hcov⟩
  refine ⟨fun s x => (χ s x+χ s (sideReflection r a s x)) • velocity hr d ha x,
    fun s => paired_field_work hr hd ha s hp hum hG hpos hz hmin (hord s) (hχ s).1 (hχ s).2.1 (hχ s).2.2.2 (hχ s).2.2.1,?_⟩
  intro x hx
  filter_upwards [hcov x hx] with y hy
  rw [←Finset.sum_smul,hy]

end BlaschkeLebesgue.ArcWorkComparison

end

section

open Set Filter Function MeasureTheory Metric Topology

open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.LogEstimate

namespace BlaschkeLebesgue.ShapeVariation

theorem scaled_power_cutoff {p : ℝ} (hp : 1<p) :
    ∃ m C : ℝ, 0 < m ∧ 0≤C ∧ ∀ (z : Plane) (d : ℝ), 0 < d →
    ∃ η : Plane→ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η⊆ball z (3*d) ∧
    (∀ x, 0≤η x ∧ η x≤1) ∧ (∀ x∈ball z d, m≤η x) ∧
    ∀ x, ‖fderiv ℝ η x‖ ≤ (C/d)*(η x)^((p-1)/p) := by
  have hsub : closedBall (0:Plane) 1 ⊆ interior (closedBall 0 2) :=
    subset_interior_iff.mpr ⟨ball 0 2,isOpen_ball,closedBall_subset_ball (by norm_num),ball_subset_closedBall⟩
  obtain ⟨ψ,m,C,hψ,hs,hb,hm,hlo,hC,hder⟩ := power_cutoff hp (isCompact_closedBall _ _)
    (Metric.nonempty_closedBall.mpr (by norm_num)) hsub
  refine ⟨m,C,hm,hC,fun z d hd => ?_⟩
  let T (x : Plane) := d⁻¹ • (x-z)
  let η := ψ ∘ T
  have hT : ContDiff ℝ ∞ T := (contDiff_id.sub contDiff_const).const_smul _
  have hη := hψ.comp hT
  have normT (x : Plane) : ‖T x‖ = dist x z/d := by
    rw [show T x=d⁻¹ • (x-z) from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le),←dist_eq_norm,div_eq_mul_inv,mul_comm]
  have hss : tsupport η⊆closedBall z (2*d) := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    have ht : T x∈tsupport ψ := subset_tsupport _ hx
    have hh : T x∈closedBall 0 2 := interior_subset (hs ht)
    rw [mem_closedBall,dist_zero_right,normT] at hh
    exact (div_le_iff₀ hd).mp hh
  have hhc := (isCompact_closedBall z (2*d)).of_isClosed_subset (isClosed_tsupport _) hss
  refine ⟨η,hη,hhc,hss.trans (closedBall_subset_ball (by linarith)),fun x => hb (T x),fun x hx => hlo _ ?_,fun x => ?_⟩
  · rw [mem_closedBall,dist_zero_right,normT,div_le_one hd]
    exact (mem_ball.mp hx).le
  · have hDT : HasFDerivAt T (d⁻¹ • ContinuousLinearMap.id ℝ Plane) x :=
      ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const z).const_smul (d⁻¹)
    have hh := ((hψ.differentiable (by simp) _).hasFDerivAt.comp x hDT).fderiv
    change ‖fderiv ℝ (ψ ∘ T) x‖≤_
    rw [hh]
    have hb' := (fderiv ℝ ψ (T x)).opNorm_comp_le (d⁻¹ • ContinuousLinearMap.id ℝ Plane)
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le),ContinuousLinearMap.norm_id,mul_one] at hb'
    calc
      _ ≤ ‖fderiv ℝ ψ (T x)‖ * d⁻¹ := hb'
      _ ≤ (C*ψ (T x)^((p-1)/p))*d⁻¹ := mul_le_mul_of_nonneg_right (hder _) (inv_nonneg.mpr hd.le)
      _ = _ := by dsimp [η]; ring

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Filter MeasureTheory Function Metric

open scoped Topology ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244 BlaschkeLebesgue.Polarization

open BlaschkeLebesgue.GroundStateConvexity BlaschkeLebesgue.DirectionalOrder

namespace BlaschkeLebesgue.ShapeVariation

private theorem barrier_forcing {K : Set Plane} (hK : IsCompact K) {p c : ℝ} (hp : 1 ≤ p)
    {b ψ : Plane → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (n : Plane)
    (hflux : ∀ x ∈ interior K, ∀ D : Plane →L[ℝ] ℝ, MixedBoundaryTests.flux p (fderiv ℝ b x) D = ψ x*D n)
    (hsource : ∀ x ∈ interior K, c ≤ -fderiv ℝ ψ x n) :
    ∀ (v : Plane → ℝ) (H : Plane → Plane →L[ℝ] ℝ), ZeroTraceTrial K p v H →
      (∀ x, 0 ≤ v x) → c*(∫ x, v x) ≤ ∫ x, MixedBoundaryTests.flux p (fderiv ℝ b x) (H x) := by
  intro v H hz hv
  have hzero := hz.vanishes hK (zero_lt_one.trans_le hp)
  have hd : Continuous (fun x => -(fderiv ℝ ψ x n)) :=
    ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).neg
  have hdc : HasCompactSupport (fun x => -(fderiv ℝ ψ x n)) := (hc.fderiv_apply ℝ n).neg
  obtain ⟨B,hB⟩ := hd.norm.bddAbove_range_of_hasCompactSupport hdc.norm
  have hi := hz.value_integrable hK hp
  have hi' : Integrable (fun x => -(fderiv ℝ ψ x n)*v x) := hi.bdd_mul hd.aestronglyMeasurable
    (.of_forall fun x => hB (mem_range_self x))
  calc
    _ = ∫ x, c*v x := (integral_const_mul _ _).symm
    _ ≤ ∫ x, -(fderiv ℝ ψ x n)*v x := integral_mono_ae (hi.const_mul _) hi' (by
      filter_upwards [hzero] with x hx
      by_cases h : x ∈ interior K
      · exact mul_le_mul_of_nonneg_right (hsource x h) (hv x)
      · simp [(hx h).1])
    _ = ∫ x, ψ x*H x n := by
      simp only [neg_mul,integral_neg]; exact (weak_integration_by_parts hp hK hz hψ hc n).symm
    _ = _ := integral_congr_ae (by
      filter_upwards [hzero] with x hx
      by_cases h : x ∈ interior K
      · exact (hflux _ h _).symm
      · simp [MixedBoundaryTests.flux,(hx h).2])

theorem slab_growth {K : Set Plane} (hK : IsCompact K) {p M D : ℝ} (hp : 1 < p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (hu : Measurable u) (hg : Measurable G) (hnn : ∀ᵐ x, 0 ≤ u x ∧ u x ≤ M)
    (hM : 0 ≤ M) (hlam : 0 ≤ firstEigenvalue K p)
    (he : (∫ x, ‖G x‖^p) = firstEigenvalue K p*(∫ x, |u x|^p)) :
    ∃ A : ℝ, 0 < A ∧ ∀ n z : Plane, ‖n‖ = 1 →
      (∀ x ∈ K, 0 ≤ ⟪n,x-z⟫ ∧ ⟪n,x-z⟫ ≤ D) →
      ∀ᵐ x, x ∈ K → u x ≤ A*⟪n,x-z⟫ := by
  let a := p-1
  have ha : 0 < a := sub_pos.mpr hp
  let c := firstEigenvalue K p*M^a+1
  have hc : 0 < c := by dsimp [c]; positivity
  let P := c/(a*Real.exp (-(a*D)))
  have hP : 0 < P := div_pos hc (mul_pos ha (Real.exp_pos _))
  let A := P^a⁻¹
  have hA : 0 < A := Real.rpow_pos_of_pos hP _
  have hAp : A^a=P := by
    rw [show A=P^a⁻¹ from rfl,←Real.rpow_mul hP.le,inv_mul_cancel₀ ha.ne',Real.rpow_one]
  refine ⟨A,hA,fun n z hn hslab => ?_⟩
  let N := InnerProductSpace.toDual ℝ Plane n
  let s (x : Plane) := ⟪n,x-z⟫
  have hs (x : Plane) : HasFDerivAt s N x := by
    simpa only [s,N,InnerProductSpace.toDual_apply_apply,inner_sub_right] using N.hasFDerivAt.sub_const (N z)
  have hss : ContDiff ℝ ∞ s := by
    simpa only [s,N,InnerProductSpace.toDual_apply_apply,inner_sub_right] using N.contDiff.sub contDiff_const (g := fun _ => N z)
  let q (x : Plane) := A*(1-Real.exp (-(s x)))
  let d (x : Plane) := A*Real.exp (-(s x))
  let W (x : Plane) := P*Real.exp (-(a*s x))
  have hq : ContDiff ℝ ∞ q := by dsimp [q]; fun_prop
  have hW : ContDiff ℝ ∞ W := by dsimp [W]; fun_prop
  have hqd (x) : fderiv ℝ q x = d x • N := by
    have h := (((hs x).neg.exp.const_sub 1).const_smul A).fderiv
    simpa only [q,d,Pi.smul_def,Pi.neg_def,smul_eq_mul,neg_smul,smul_neg,neg_neg,smul_smul] using h
  have hWd (x) : fderiv ℝ W x n = -(a*W x) := by
    have h := (((hs x).const_smul a).neg.exp.const_smul P).fderiv
    have he' : N n=1 := by simp [N,InnerProductSpace.toDual_apply_apply,hn]
    change (fderiv ℝ (fun y => P • Real.exp (-(a • s y))) x) n = _
    simp only [Pi.smul_def,Pi.neg_def] at h
    rw [h]
    simp only [smul_apply,neg_apply,he',smul_eq_mul]
    dsimp [W]
    ring
  have hq0 (x) (hx : x ∈ K) : 0 ≤ q x :=
    mul_nonneg hA.le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hslab x hx).1)))
  have hw (x) (hx : x ∈ K) : c ≤ a*W x := by
    have hm := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (hslab x hx).2 ha.le))
    have he' : P*(a*Real.exp (-(a*D))) = c := div_mul_cancel₀ _ (mul_pos ha (Real.exp_pos _)).ne'
    change c ≤ a*(P*Real.exp (-(a*s x)))
    nlinarith only [he',mul_le_mul_of_nonneg_left hm (mul_nonneg ha.le hP.le)]
  obtain ⟨R,hR,hball⟩ := hK.isBounded.subset_ball_lt 0 (0:Plane)
  let η : ContDiffBump (0:Plane) := ⟨R,R+1,hR,by linarith⟩
  let ψ (x : Plane) := η x*W x
  have hψ : ContDiff ℝ ∞ ψ := η.contDiff.mul hW
  have hψc : HasCompactSupport ψ := η.hasCompactSupport.mul_right
  have hψe (x) (hx : x ∈ K) : ψ =ᶠ[𝓝 x] W := by
    filter_upwards [η.eventuallyEq_one_of_mem_ball (hball hx)] with y hy
    change η y*W y = W y; rw [show η y=1 from hy,one_mul]
  have hflux (x) (H : Plane →L[ℝ] ℝ) : MixedBoundaryTests.flux p (d x • N) H = W x*H n := by
    have hd : 0 < d x := mul_pos hA (Real.exp_pos _)
    have hN : ‖N‖ = 1 := ((InnerProductSpace.toDual ℝ Plane).norm_map n).trans hn
    have hpow : (d x)^(p-2)*d x = (d x)^a := by
      rw [←Real.rpow_add_one hd.ne']; congr 1; dsimp [a]; ring
    have hWpow : (d x)^a = W x := by
      rw [show d x=A*Real.exp (-(s x)) from rfl,Real.mul_rpow hA.le (Real.exp_pos _).le,hAp,←Real.exp_mul]
      dsimp [W]; ring_nf
    unfold MixedBoundaryTests.flux
    simp only [norm_smul,Real.norm_of_nonneg hd.le,hN,mul_one,map_smul,
      real_inner_smul_left]
    rw [show (InnerProductSpace.toDual ℝ Plane).symm N = n from (InnerProductSpace.toDual ℝ Plane).symm_apply_apply _]
    change (d x)^(p-2)*(d x*⟪n,(InnerProductSpace.toDual ℝ Plane).symm H⟫) = W x*H n
    rw [←mul_assoc,hpow,hWpow,real_inner_comm,InnerProductSpace.toDual_symm_apply]
  have hδ (δ : ℝ) (hδ : 0 < δ) : ∀ᵐ x, x ∈ K → u x ≤ q x+2*δ := by
    let b (x : Plane) := η x*(q x+2*δ+clip δ (-q x))
    have hb : ContDiff ℝ ∞ b := η.contDiff.mul ((hq.add contDiff_const).add ((smooth_clip δ).comp hq.neg))
    have hbc : HasCompactSupport b := η.hasCompactSupport.mul_right
    have hb0 (x : Plane) : 0 ≤ b x := by
      apply mul_nonneg η.nonneg
      linarith [(clip_bounds hδ (-q x)).2.2,le_max_right 0 (-q x)]
    have hbe (x) (hx : x ∈ K) : b =ᶠ[𝓝 x] fun y => q y+2*δ := by
      have hv := hq.continuous.neg.continuousAt.eventually_lt_const (show -q x<δ by linarith [hq0 x hx])
      filter_upwards [η.eventuallyEq_one_of_mem_ball (hball hx),hv] with y hy hy'
      change η y*(q y+2*δ+clip δ (-q y))=_
      rw [show η y=1 from hy,clip_zero hδ (show -q y≤δ from hy'.le),add_zero,one_mul]
    have hbd (x) (hx : x ∈ K) : fderiv ℝ b x = d x • N := by
      rw [(hbe x hx).fderiv_eq, fderiv_add_const,hqd]
    have hbar := barrier_forcing hK hp.le (hψ.of_le (by simp)) hψc n
      (b := b) (fun x hx H => by rw [hbd x (interior_subset hx),hflux,(hψe x (interior_subset hx)).eq_of_nhds])
      (c := c) (fun x hx => by rw [(hψe x (interior_subset hx)).fderiv_eq,hWd,neg_neg]; exact hw x (interior_subset hx))
    have h := below_strict_barrier hK hp hz hu hg hnn hlam he hb hb0 hbc
      (by change firstEigenvalue K p*M^a < firstEigenvalue K p*M^a+1; linarith) hbar
    exact h.mono fun x hx hmem => hx.trans_eq (hbe x hmem).eq_of_nhds
  let ε (j : ℕ) := 1/((j:ℝ)+1)
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  filter_upwards [ae_all_iff.mpr fun j => hδ (ε j) (hε j)] with x hx
  intro hmem
  have hlim : Tendsto (fun j => q x+2*ε j) atTop (𝓝 (q x)) := by
    simpa only [mul_zero,add_zero] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2).const_add (q x)
  have hle := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim (fun j => hx j hmem)
  exact hle.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(s x))]) hA.le)

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Filter Function MeasureTheory Metric Topology

open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.GroundStateConvexity BlaschkeLebesgue.MixedBoundaryTests BlaschkeLebesgue.LogEstimate

namespace BlaschkeLebesgue.ShapeVariation

private theorem absorb_cross {p C s : ℝ} (hp : 1<p) (hC : 0≤C) (hs : 0 ≤ s) :
    C*s^(p-1) ≤ s^p/2+C*(2*C)^(p-1) := by
  have hn : 0 ≤ s^p := Real.rpow_nonneg hs _
  have ha : 0 ≤ s^(p-1) := Real.rpow_nonneg hs _
  rcases le_total s (2*C) with h|h
  · linarith only [hn,mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs h (sub_nonneg.mpr hp.le)) hC]
  · rcases hs.eq_or_lt with he|he
    · simp [←he,Real.zero_rpow (sub_pos.mpr hp).ne',Real.zero_rpow (zero_lt_one.trans hp).ne',
        mul_nonneg hC (Real.rpow_nonneg (by positivity : 0≤2*C) _)]
    · have hh : s^(p-1)*s=s^p := by rw [←Real.rpow_add_one he.ne',sub_add_cancel]
      have h1 := mul_le_mul_of_nonneg_left h ha
      rw [hh] at h1
      nlinarith only [h1,mul_nonneg hC (Real.rpow_nonneg (by positivity : 0≤2*C) (p-1))]

private theorem lower_flux {p η C : ℝ} (hp : 1<p) (hη : 0≤η) (hC : 0≤C) (G Z : Plane →L[ℝ] ℝ)
    (hZ : ‖Z‖≤C*η^((p-1)/p)) :
    η*‖G‖^p/2 ≤ flux p G (η • G+Z)+C*(2*C)^(p-1) := by
  let s := η^(1/p)*‖G‖
  have hs : 0 ≤ s := mul_nonneg (Real.rpow_nonneg hη _) (norm_nonneg _)
  have h1 : s^p = η*‖G‖^p := by
    rw [show s=η^(1/p)*‖G‖ from rfl,Real.mul_rpow (Real.rpow_nonneg hη _) (norm_nonneg _),
      ←Real.rpow_mul hη,one_div_mul_cancel (zero_lt_one.trans hp).ne',Real.rpow_one]
  have h2 : s^(p-1)=η^((p-1)/p)*‖G‖^(p-1) := by
    rw [show s=η^(1/p)*‖G‖ from rfl,Real.mul_rpow (Real.rpow_nonneg hη _) (norm_nonneg _),←Real.rpow_mul hη]
    ring_nf
  have hc := (flux_bound hp G Z).trans (mul_le_mul_of_nonneg_left hZ (Real.rpow_nonneg (norm_nonneg _) _))
  have hh := absorb_cross hp hC hs
  rw [h1,h2] at hh
  have hf : flux p G (η • G+Z)=η*‖G‖^p+flux p G Z := by
    simpa only [one_smul,one_mul,flux_self hp] using flux_add_smul p η 1 G G Z
  rw [hf]
  nlinarith only [neg_abs_le (flux p G Z),hc,hh]

private theorem weighted_mass {p u η : ℝ} (hp : 1<p) (hu : 0≤u) :
    |u|^(p-2)*(u*(η*u))=η*u^p := by
  rcases hu.eq_or_lt with h|h
  · simp [←h,Real.zero_rpow (zero_lt_one.trans hp).ne']
  · have hh : u^(p-2)*(u*u)=u^p := by
      rw [←sq,←Real.rpow_two,←Real.rpow_add h]; congr 1; ring
    rw [abs_of_nonneg h.le]
    linarith only [congrArg (fun t : ℝ => η*t) hh]

theorem weighted_boundary_energy {p M C : ℝ} (hp : 1<p) {K : Set Plane} (hK : IsCompact K)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (hu : Measurable u) (hG : Measurable G) (hb : ∀ᵐ x, 0≤u x ∧ u x≤M) (hlam : 0≤firstEigenvalue K p)
    (he : (∫ x, ‖G x‖^p)=firstEigenvalue K p*(∫ x, |u x|^p))
    {η : Plane→ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηb : ∀ x, 0≤η x ∧ η x≤1)
    {S : Set Plane} (hSf : volume S≠⊤) (hs : tsupport η⊆S)
    (hC : 0≤C) (hd : ∀ᵐ x ∂volume.restrict S, ‖u x • fderiv ℝ η x‖≤C*(η x)^((p-1)/p)) :
    (∫ x in S, η x*‖G x‖^p) ≤ 2*(firstEigenvalue K p*M^p+C*(2*C)^(p-1))*volume.real S := by
  let v := fun x => η x*u x
  let H := fun x => η x • G x+u x • fderiv ℝ η x
  have hv : Measurable v := hη.continuous.measurable.mul hu
  have hH : Measurable H := (hη.continuous.measurable.smul hG).add (hu.smul (hη.continuous_fderiv (by simp)).measurable)
  have hvz := hz.mul_smooth hK hp.le hη hηc
  have hw := ground_state_weak_equation hK hp hz hvz hu hv hG hH he
  let F := fun x => flux p (G x) (H x)
  let E := fun x => η x*‖G x‖^p
  let T := C*(2*C)^(p-1)
  have hp0 := zero_lt_one.trans hp
  have hfi : Integrable F := integrable_flux hp hz.2.1 hvz.2.1 hG hH
  have hei : Integrable E := (energy_integrable hp0 hz.2.1).bdd_mul hη.continuous.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_of_nonneg (hηb x).1).le.trans (hηb x).2)
  have hfo {x : Plane} (hx : x∉S) : F x=0 := by
    have ho : x∉tsupport η := fun h => hx (hs h)
    simp [F,H,flux,image_eq_zero_of_notMem_tsupport ho,fderiv_of_notMem_tsupport ℝ ho]
  have hvo {x : Plane} (hx : x∉S) : |u x|^(p-2)*(u x*v x)=0 := by
    simp [v,image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))]
  change (∫ x, F x)=firstEigenvalue K p*(∫ x, |u x|^(p-2)*(u x*v x)) at hw
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) (fun x hh => hfo hh),
    ←setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) (fun x hh => hvo hh)] at hw
  have hmass : (∫ x in S, |u x|^(p-2)*(u x*v x))≤volume.real S*M^p := by
    rw [←show (∫ _ : Plane in S, M^p)=volume.real S*M^p by rw [setIntegral_const,smul_eq_mul]]
    apply integral_mono_of_nonneg (g := fun _ => M^p) (μ := volume.restrict S) (f := fun x => |u x|^(p-2)*(u x*v x)) (by
      filter_upwards [ae_restrict_of_ae hb] with x hx
      change 0 ≤ |u x|^(p-2)*(u x*(η x*u x))
      rw [weighted_mass hp hx.1]
      exact mul_nonneg (hηb x).1 (Real.rpow_nonneg hx.1 _)) (integrableOn_const (C := M^p) hSf)
    · filter_upwards [ae_restrict_of_ae hb] with x hx
      change |u x|^(p-2)*(u x*(η x*u x))≤_
      rw [weighted_mass hp hx.1]
      exact (mul_le_of_le_one_left (Real.rpow_nonneg hx.1 _) (hηb x).2).trans (Real.rpow_le_rpow hx.1 hx.2 hp0.le)
  have hpoint : (∫ x in S, E x/2)≤∫ x in S, F x+T := by
    apply integral_mono_ae (hei.integrableOn.div_const _) (hfi.integrableOn.add (integrableOn_const hSf))
    exact hd.mono fun x hx => lower_flux hp (hηb x).1 hC (G x) _ hx
  rw [integral_div,integral_add hfi.integrableOn (integrableOn_const hSf),setIntegral_const,smul_eq_mul,hw] at hpoint
  change (∫ x in S, E x)≤2*(firstEigenvalue K p*M^p+T)*volume.real S
  nlinarith only [hpoint,mul_le_mul_of_nonneg_left hmass hlam]

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Filter Function MeasureTheory Metric Topology

open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.GroundStateConvexity BlaschkeLebesgue.CircularSectors

open BlaschkeLebesgue.CircularHexagons BlaschkeLebesgue.Caps

namespace BlaschkeLebesgue.ShapeVariation

private lemma ball_area (z : Plane) {d : ℝ} (hd : 0≤d) : volume.real (ball z d)=d^2*Real.pi := by
  simp only [Measure.real,EuclideanSpace.volume_ball_fin_two,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hd,ENNReal.toReal_ofReal Real.pi_pos.le]

theorem energy_growth_of_linear {p M A : ℝ} (hp : 1<p) {K : Set Plane} (hK : IsCompact K)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (hu : Measurable u) (hG : Measurable G) (hb : ∀ᵐ x, 0≤u x ∧ u x≤M) (hlam : 0≤firstEigenvalue K p)
    (he : (∫ x, ‖G x‖^p)=firstEigenvalue K p*(∫ x, |u x|^p)) (hA : 0≤A) :
    ∃ B>0, ∀ z : Plane, (∀ᵐ x, u x≤A*dist x z) → ∀ d : ℝ, 0 < d →
      (∫ x in ball z d, (‖G x‖^p+|u x|^p)) ≤ B*d^2 := by
  obtain ⟨m,C,hm,hC,hcut⟩ := scaled_power_cutoff hp
  let L := 3*A*C
  have hL : 0≤L := by dsimp [L]; positivity
  let Q := 2*(firstEigenvalue K p*M^p+L*(2*L)^(p-1))
  let B := Q*9*Real.pi/m+M^p*Real.pi
  refine ⟨|B|+1,by positivity,fun z hlin d hd => ?_⟩
  obtain ⟨η,hη,hc,hs,hbη,hlo,hD⟩ := hcut z d hd
  let S := ball z (3*d)
  let T := ball z d
  have hTS : T⊆S := ball_subset_ball (by linarith)
  have hSf : volume S≠⊤ := measure_ball_lt_top.ne
  have hTf : volume T≠⊤ := measure_ball_lt_top.ne
  have hSm : MeasurableSet S := measurableSet_ball
  have hTm : MeasurableSet T := measurableSet_ball
  have hdη : ∀ᵐ x ∂volume.restrict S, ‖u x • fderiv ℝ η x‖≤L*(η x)^((p-1)/p) := by
    filter_upwards [ae_restrict_mem hSm,ae_restrict_of_ae hlin,ae_restrict_of_ae hb] with x hxs hx hmM
    have hu' : u x≤A*(3*d) := hx.trans (mul_le_mul_of_nonneg_left (mem_ball.mp hxs).le hA)
    rw [norm_smul,Real.norm_of_nonneg hmM.1]
    apply (mul_le_mul hu' (hD x) (norm_nonneg _) (mul_nonneg hA (by positivity))).trans_eq
    dsimp [L]; field_simp
  have hB' := weighted_boundary_energy hp hK hz hu hG hb hlam he hη hc hbη hSf hs hL hdη
  let E := fun x => ‖G x‖^p
  have hEi : Integrable E := energy_integrable (zero_lt_one.trans hp) hz.2.1
  have hηE : Integrable (fun x => η x*E x) := hEi.bdd_mul hη.continuous.aestronglyMeasurable
    (.of_forall fun x => (Real.norm_of_nonneg (hbη x).1).le.trans (hbη x).2)
  have hmi : Integrable (fun x => |u x|^p) := by simpa only [Real.norm_eq_abs] using energy_integrable (zero_lt_one.trans hp) hz.1
  have hmass : (∫ x in T, |u x|^p)≤M^p*volume.real T := by
    rw [mul_comm,←show (∫ _ : Plane in T, M^p)=volume.real T*M^p by rw [setIntegral_const,smul_eq_mul]]
    apply integral_mono_ae (hmi.integrableOn (s := T)) (integrableOn_const (C := M^p) hTf)
    filter_upwards [ae_restrict_of_ae hb] with x hx
    change |u x|^p≤M^p
    rw [abs_of_nonneg hx.1]
    exact Real.rpow_le_rpow hx.1 hx.2 (zero_lt_one.trans hp).le
  have henergy : m*(∫ x in T, E x)≤Q*volume.real S := by
    rw [←integral_const_mul]
    apply le_trans (b := ∫ x in T, η x*E x)
    · apply integral_mono_ae (hEi.integrableOn.const_mul _) hηE.integrableOn
      filter_upwards [ae_restrict_mem hTm] with x hx
      exact mul_le_mul_of_nonneg_right (hlo _ hx) (Real.rpow_nonneg (norm_nonneg _) _)
    · exact (integral_mono_measure (Measure.restrict_mono hTS le_rfl)
        (.of_forall fun x => mul_nonneg (hbη x).1 (Real.rpow_nonneg (norm_nonneg _) _)) hηE.integrableOn).trans hB'
  have hEs : (∫ x in T, E x) ≤ (Q/m)*((3*d)^2*Real.pi) := by
    rw [mul_comm] at henergy
    have hh := (le_div_iff₀ hm).mpr henergy
    change _ ≤ Q*volume.real (ball z (3*d))/m at hh
    rw [ball_area _ (by positivity)] at hh
    linarith only [hh,div_mul_eq_mul_div Q m ((3*d)^2*Real.pi)]
  rw [show volume.real T=d^2*Real.pi from ball_area z hd.le] at hmass
  change (∫ x in T, E x+|u x|^p) ≤ _
  rw [integral_add hEi.integrableOn hmi.integrableOn]
  calc
    _ ≤ (Q/m)*((3*d)^2*Real.pi)+M^p*(d^2*Real.pi) := add_le_add hEs hmass
    _ = B*d^2 := by dsimp [B]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [le_abs_self B]) (sq_nonneg _)

theorem hexagon_boundary_energy {p M r : ℝ} (hp : 1<p)
    (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r≤1/2) {w : Fin 3→Plane} (hw : IsEquilateralFrame w)
    (hK : IsCompact (circularHexagon r w)) {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ}
    (hz : ZeroTraceTrial (circularHexagon r w) p u G) (hu : Measurable u) (hG : Measurable G)
    (hb : ∀ᵐ x, 0≤u x ∧ u x≤M) (hM : 0≤M) (hlam : 0≤firstEigenvalue (circularHexagon r w) p)
    (he : (∫ x, ‖G x‖^p)=firstEigenvalue (circularHexagon r w) p*(∫ x, |u x|^p)) :
    ∃ B>0, ∀ z∈frontier (circularHexagon r w), ∀ d : ℝ, 0 < d →
      (∫ x in ball z d, (‖G x‖^p+|u x|^p)) ≤ B*d^2 := by
  let K := circularHexagon r w
  obtain ⟨A,hA,hAg⟩ := slab_growth (D := 2) hK hp hz hu hG hb hM hlam he
  obtain ⟨B,hB,hE⟩ := energy_growth_of_linear hp hK hz hu hG hb hlam he hA.le
  refine ⟨B,hB,fun z hz' => hE z ?_⟩
  rw [frontier_hexagon hlo hhi hw] at hz'
  obtain ⟨s,hs⟩ := mem_iUnion.mp hz'
  let c := sideCenter r w s
  let n := c-z
  have hn : ‖n‖=1 := by
    change ‖c-z‖=1
    rw [←dist_eq_norm,dist_comm]
    exact mem_sphere.mp hs.2
  have hKK : K⊆closedBall c 1 := by
    change circularHexagon r w⊆closedBall c 1
    rw [hexagon_eq_disks hlo hhi hw]; exact iInter_subset _ s
  have hslab (x : Plane) (hx : x∈K) : 0≤⟪n,x-z⟫ ∧ ⟪n,x-z⟫≤2 := by
    have hx1 : ‖x-c‖≤1 := by rw [←dist_eq_norm]; exact hKK hx
    have hbnd := (abs_real_inner_le_norm n (x-c)).trans (by simpa only [hn,one_mul] using hx1)
    have heq : x-z = x-c+n := by dsimp [n]; abel
    rw [heq,inner_add_right,real_inner_self_eq_norm_sq,hn,one_pow]
    exact ⟨by linarith [(abs_le.mp hbnd).1],by linarith [(abs_le.mp hbnd).2]⟩
  filter_upwards [hAg n z hn hslab,hz.vanishes hK (zero_lt_one.trans hp)] with x hx hxo
  by_cases hxK : x∈K
  · apply (hx hxK).trans
    apply mul_le_mul_of_nonneg_left _ hA.le
    simpa only [hn,one_mul,dist_eq_norm] using real_inner_le_norm n (x-z)
  · rw [(hxo (fun h => hxK (interior_subset h))).1]
    exact mul_nonneg hA.le dist_nonneg

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Metric Filter Function MeasureTheory

open scoped Topology ContDiff ENNReal

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.Caps BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.MixedBoundaryTests

open BlaschkeLebesgue.HexagonStressTensor BlaschkeLebesgue.HexagonShapeBound

open BlaschkeLebesgue.CircularSectors BlaschkeLebesgue.CircularHexagons BlaschkeLebesgue.HexagonCoefficients

open BlaschkeLebesgue.ReflectedBoundaryStress BlaschkeLebesgue.LocalDiskWork

open BlaschkeLebesgue.ComparisonCells BlaschkeLebesgue.GroundStateConvexity

open BlaschkeLebesgue.CornerCutoffs BlaschkeLebesgue.ArcTrimming BlaschkeLebesgue.ArcWorkComparison

namespace BlaschkeLebesgue.HexagonGroundControl

theorem ground_control_of_patch_order {r p : ℝ} (hr : r∈Ioo rLo rHi) {a : Fin 3→Plane}
    (ha : IsEquilateralFrame a) (hp : 1<p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} {M : ℝ}
    (hu : Measurable u) (hG : Measurable G) (hb : ∀ᵐ x, u x∈Icc 0 M)
    (hz : ZeroTraceTrial (circularHexagon r a) p u G) (hmass : energy p volume u=1)
    (henergy : energy p volume G=firstEigenvalue (circularHexagon r a) p)
    (hord : ∀ s : Side, ∀ᵐ x, x∈patch r a s → dist x ((-r) • a s.val.2)≤dist x ((1-r) • a s.val.1) →
      u (sideReflection r a s x)≤u x) :
    let K := circularHexagon r a
    ∃ C : ℝ, GroundData K p u G ∧
      signedEnergy p (firstEigenvalue K p) u G=0 ∧
      (∀ z∈marked r a, ∀ δ : ℝ, 0<δ → (∫ x in ball z δ, (‖G x‖^p+|u x|^p)) ≤ C*δ^2) ∧
      ∀ d : ℝ, 0<d → ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ W : Side→Plane→Plane,
        (∀ s, ContDiff ℝ ∞ (W s) ∧ HasCompactSupport (W s) ∧
          stressWork p (firstEigenvalue K p) u G (fderiv ℝ (W s))≤0) ∧
        ∀ x∈frontier K, (fun y => ∑ s : Side, W s y) =ᶠ[𝓝 x]
          fun y => trim (marked r a) δ y • velocity hr d ha y := by
  let K := circularHexagon r a
  have hgeom := BlaschkeLebesgue.RadialDeformation.hexagon_gaugeBody hr.1.le hr.2.le ha
  have hK : IsCompact K := (isCompact_closedBall (0:Plane) 1).of_isClosed_subset hgeom.closed hgeom.outer
  have hmass' : (∫ x, |u x|^p)=1 := by simpa only [energy,Real.norm_eq_abs] using hmass
  have hE : (∫ x, ‖G x‖^p) = firstEigenvalue K p * (∫ x, |u x|^p) := by
    rw [hmass',mul_one]; exact henergy
  have hlam : 0≤firstEigenvalue K p := henergy ▸ integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  obtain ⟨x,hx⟩ := hb.exists
  have hM : 0≤M := hx.1.trans hx.2
  obtain ⟨C,_,hc⟩ := hexagon_boundary_energy hp hr.1.le hr.2.le ha hK hz hu hG hb hM hlam hE
  have hmin : signedEnergy p (firstEigenvalue K p) u G=0 := sub_eq_zero.mpr hE
  have hgd : GroundData K p u G := ⟨hu,hG,hz,hmass',henergy,
    fun _ _ hv hvm hHm => ground_state_weak_equation hK hp hz hv hu hvm hG hHm hE⟩
  exact ⟨C,hgd,hmin,fun z h => hc z (marked_frontier ⟨hr.1.le,hr.2.le⟩ ha h),
    fun d hd => exists_work_partition hr hd ha hp hu hG (hb.mono fun _ h => h.1) hz hmin hord⟩

end BlaschkeLebesgue.HexagonGroundControl

end

section

open Set Metric Filter Function MeasureTheory OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.RadialDeformation

open scoped Topology ContDiff NNReal

namespace BlaschkeLebesgue.GluedLipschitz

theorem anchored {f : Plane → Plane} {C : ℝ≥0}
    (h : ∀ x, ∀ᶠ y in 𝓝 x, dist (f y) (f x)≤ (C:ℝ)*dist y x) : LipschitzWith C f := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun x =>
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (h x)
      (by have hc : Continuous (fun y : Plane => (C:ℝ)*dist y x) := by fun_prop
          simpa using (hc.tendsto x)))
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  let L := AffineMap.lineMap (k:=ℝ) x y
  let g := fun t : ℝ => dist (f (L t)) (f x)
  let D := (C:ℝ)*dist x y
  have hL : Continuous L := L.continuous_of_finiteDimensional
  have hg : Continuous g := (hf.comp hL).dist continuous_const
  have hB : Continuous (fun t : ℝ => D*t) := continuous_const.mul continuous_id
  have h1 := image_le_of_liminf_slope_right_le_deriv_boundary (a:=0) (b:=1) (f:=g) (B:=fun t => D*t) (B':=fun _ => D)
    hg.continuousOn (by simp [g,L]) hB.continuousOn
    (fun t _ => by simpa using ((hasDerivAt_id t).const_mul D).hasDerivWithinAt (s:=Ici t))
  have hb : g 1≤D*1 := by
    apply h1 _ (right_mem_Icc.mpr zero_le_one)
    intro t _ k hk
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin,(hL.continuousAt.tendsto.eventually (h (L t))).filter_mono (nhdsWithin_le_nhds (s:=Ioi t))] with v hv he
    change t<v at hv
    change dist (f (L v)) (f (L t)) ≤ _ at he
    have hdist : dist (L v) (L t) = (v-t)*dist x y := by rw [dist_lineMap_lineMap,Real.dist_eq,abs_of_pos (sub_pos.mpr hv)]
    rw [hdist] at he
    rw [slope_def_field,div_lt_iff₀ (sub_pos.mpr hv)]
    have htri := dist_triangle (f (L v)) (f (L t)) (f x)
    change dist (f (L v)) (f x)-dist (f (L t)) (f x)<k*(v-t)
    have hK := mul_lt_mul_of_pos_right hk (sub_pos.mpr hv)
    dsimp only [D] at hK
    nlinarith only [htri,he,hK]
  simpa [g,L,D,dist_comm (f y) (f x)] using hb

theorem glue {ι : Type*} [Fintype ι] {S : ι→Set Plane} (hc : ∀ i, IsClosed (S i))
    (hcov : ∀ x, ∃ i, x∈S i) {F : Plane→Plane} (f : ι→Plane→Plane)
    (hF : ∀ i x, x∈S i → F x=f i x) (hL : ∀ i, ∃ C, LipschitzWith C (f i)) :
    ∃ C, LipschitzWith C F := by
  classical
  choose c h using hL
  let C := ∑ i, c i
  refine ⟨C,anchored (fun x => ?_)⟩
  have hn : ∀ᶠ y in 𝓝 x, ∀ i, y∈S i → x∈S i := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hx : x∈S i
    · exact Eventually.of_forall fun _ _ => hx
    · filter_upwards [(hc i).isOpen_compl.mem_nhds hx] with y hy using fun h => False.elim (hy h)
  filter_upwards [hn] with y hy
  obtain ⟨i,hi⟩ := hcov y
  rw [hF i y hi,hF i x (hy i hi)]
  have hb : c i ≤ C := Finset.single_le_sum (fun j _ => bot_le (a:=c j)) (Finset.mem_univ i)
  exact (h i |>.dist_le_mul y x).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) dist_nonneg)

theorem radial_lipschitz {g : Plane→Plane} {C : ℝ≥0} (h : LipschitzWith C g)
    {B : ℝ} (hB : ∀ x, ‖g x‖≤B) : ∃ K, LipschitzWith K (fun x : Plane => ‖x‖ • g (direction x)) := by
  have hB0 : 0≤B := (norm_nonneg _).trans (hB 0)
  refine ⟨⟨2*(C:ℝ)+B,by positivity⟩,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro x y
  have hd (x : Plane) : ‖direction x‖≤1 := by
    by_cases hx : x=0
    · simp [hx,direction]
    · exact (direction_norm hx).le
  have hDir : ‖x‖*dist (direction x) (direction y) ≤ 2*dist x y := by
    have H := dist_triangle x y (‖x‖ • direction y)
    have hy : dist y (‖x‖ • direction y)≤dist x y := by
      calc _ = ‖(‖y‖-‖x‖) • direction y‖ := by rw [sub_smul,norm_smul_direction,dist_eq_norm]
           _ ≤ |‖y‖-‖x‖| := by rw [norm_smul,Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg _) (hd _)
           _ ≤ dist x y := by rw [dist_comm,dist_eq_norm]; exact abs_norm_sub_norm_le ..
    have e := dist_smul₀ ‖x‖ (direction x) (direction y)
    rw [norm_smul_direction,Real.norm_of_nonneg (norm_nonneg x)] at e
    rw [←e]
    linarith
  calc
    _ ≤ dist (‖x‖ • g (direction x)) (‖x‖ • g (direction y)) + dist (‖x‖ • g (direction y)) (‖y‖ • g (direction y)) := dist_triangle ..
    _ = ‖x‖*dist (g (direction x)) (g (direction y)) + |‖x‖-‖y‖| *‖g (direction y)‖ := by
      rw [dist_smul₀,Real.norm_of_nonneg (norm_nonneg _),dist_eq_norm (‖x‖ • g (direction y)),←sub_smul,norm_smul,Real.norm_eq_abs]
    _ ≤ ‖x‖*(C*dist (direction x) (direction y))+dist x y*B :=
      add_le_add (mul_le_mul_of_nonneg_left (h.dist_le_mul _ _) (norm_nonneg _))
        (mul_le_mul (by rw [dist_eq_norm]; exact abs_norm_sub_norm_le ..) (hB _) (norm_nonneg _) dist_nonneg)
    _ ≤ _ := by change _ ≤ (2*(C:ℝ)+B)*dist x y; nlinarith only [mul_le_mul_of_nonneg_left hDir C.coe_nonneg]

end BlaschkeLebesgue.GluedLipschitz

end

section

open Set Metric Filter Function MeasureTheory OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.Caps BlaschkeLebesgue.H2Endpoints BlaschkeLebesgue.CircularSectors

open BlaschkeLebesgue.CircleRadii BlaschkeLebesgue.RadialDeformation BlaschkeLebesgue.HexagonCoefficients

open BlaschkeLebesgue.HexagonStressTensor BlaschkeLebesgue.ArcPatches BlaschkeLebesgue.LocalizedRadiusWork

open BlaschkeLebesgue.BoundaryPartition BlaschkeLebesgue.GluedLipschitz

open scoped Topology ContDiff NNReal RealInnerProductSpace

namespace BlaschkeLebesgue.ActualVelocity

theorem cone_closed {u : Fin 3→Plane} (hu : IsEquilateralFrame u) (s : Side) : IsClosed (sideCone u s) := by
  let e:=u s.val.1
  let f:=-u s.val.2
  let L := fun x : Plane => 2*⟪x,e⟫-⟪x,f⟫
  let M := fun x : Plane => 2*⟪x,f⟫-⟪x,e⟫
  have he : ‖e‖=1 := hu.1 _
  have hf : ‖f‖=1 := by simp [f,hu.1]
  have hef : ⟪e,f⟫=1/2 := by dsimp [e,f]; rw [inner_neg_right,frame_inner hu s.property]; ring
  have hfe : ⟪f,e⟫=1/2 := (real_inner_comm e f).trans hef
  have coords (l m : ℝ) : L (l • e+m • f)=3*l/2 ∧ M (l • e+m • f)=3*m/2 := by
    simp only [L,M,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,he,hf,hef,hfe]
    constructor <;> ring
  have h : sideCone u s={x | 0≤L x} ∩ {x | 0≤M x} := by
    ext x
    constructor
    · rintro ⟨l,m,hl,hm,rfl⟩
      change 0≤L (l • e+m • f) ∧ 0≤M (l • e+m • f)
      rw [(coords ..).1,(coords ..).2]; exact ⟨by positivity,by positivity⟩
    · obtain ⟨l,m,hx⟩ := span_axes he hf hef x
      rintro ⟨hl,hm⟩
      change 0≤L x at hl; change 0≤M x at hm
      rw [hx,(coords ..).1] at hl
      rw [hx,(coords ..).2] at hm
      exact ⟨l,m,by linarith,by linarith,hx⟩
  rw [h]
  exact (isClosed_le continuous_const (by dsimp [L]; fun_prop)).inter
    (isClosed_le continuous_const (by dsimp [M]; fun_prop))

noncomputable def sectorVelocity (r d : ℝ) (u : Fin 3→Plane) (s : Side) (x : Plane) :=
  deriv (fun t => branch r (r+d*t) u s x) 0

theorem sector_velocity_smooth {r : ℝ} (hr : r∈Ioo rLo rHi) (d : ℝ) {u : Fin 3→Plane}
    (hu : IsEquilateralFrame u) (s : Side) {x : Plane} (hx : x≠0) : ContDiffAt ℝ ∞ (sectorVelocity r d u s) x := by
  let F : ℝ×Plane→Plane := fun z => branch r (r+d*z.1) u s z.2
  have hf {y : Plane} (hy : y≠0) : ContDiffAt ℝ ∞ F (0,y) :=
    branch_param_smooth contDiffAt_const (by fun_prop) contDiffAt_snd hr (by simpa using hr) hy hu s
  apply ((rate_smooth (hf hx)).comp x (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy using (time_derivative (hf hy)).deriv

theorem sector_velocity_zero (r d : ℝ) (u : Fin 3→Plane) (s : Side) : sectorVelocity r d u s 0=0 := by
  simp [sectorVelocity,branch]

theorem sector_velocity_smul (r d : ℝ) (u : Fin 3→Plane) (s : Side) {k : ℝ} (hk : 0<k) (x : Plane) :
    sectorVelocity r d u s (k • x)=k • sectorVelocity r d u s x := by
  unfold sectorVelocity
  have hm (t : ℝ) : branch r (r+d*t) u s (k • x)=k • branch r (r+d*t) u s x := by
    simp only [branch,direction_smul hk,smul_smul]; rw [mul_comm]
  rw [funext hm]
  exact deriv_fun_const_smul_field k (fun t => branch r (r+d*t) u s x)

theorem sector_velocity_lipschitz {r : ℝ} (hr : r∈Ioo rLo rHi) (d : ℝ) {u : Fin 3→Plane}
    (hu : IsEquilateralFrame u) (s : Side) : ∃ C, LipschitzWith C (sectorVelocity r d u s) := by
  let V := sectorVelocity r d u s
  have hsub : sphere (0:Plane) 1 ⊆ {0}ᶜ := by
    intro x hx h0; change x=0 at h0; simp [h0] at hx
  obtain ⟨χ,hχ,hk,hs,_,h1⟩ := smooth_cut (isCompact_sphere (0:Plane) 1) isClosed_singleton.isOpen_compl hsub
  let g := fun x => χ x • V x
  have hg : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x∈tsupport χ
    · exact hχ.contDiffAt.smul (sector_velocity_smooth hr d hu s (hs hx))
    · apply (contDiffAt_const (c:=(0:Plane))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
      simp [g,image_eq_zero_of_notMem_tsupport hy]
  have hkg : HasCompactSupport g := hk.smul_right
  obtain ⟨C,hC⟩ := hg.lipschitzWith_of_hasCompactSupport hkg (by simp)
  obtain ⟨B,hB⟩ := hkg.exists_bound_of_continuous hg.continuous
  obtain ⟨K,hK⟩ := radial_lipschitz hC hB
  refine ⟨K,?_⟩
  have eq : (fun x => ‖x‖ • g (direction x))=V := by
    funext x
    by_cases hx : x=0
    · simp [hx,V,sector_velocity_zero]
    · have hn : direction x ∈sphere 0 1 := by simpa using direction_norm hx
      change ‖x‖ • (χ (direction x) • V (direction x))=V x
      rw [(h1 _ hn).self_of_nhds,one_smul,show ‖x‖ • V (direction x)=V (‖x‖ • direction x)
        from (sector_velocity_smul r d u s (norm_pos_iff.mpr hx) _).symm,norm_smul_direction]
  rw [eq] at hK
  exact hK

theorem velocity_lipschitz {r : ℝ} (hr : r∈Ioo rLo rHi) (d : ℝ) {u : Fin 3→Plane}
    (hu : IsEquilateralFrame u) : ∃ C, LipschitzWith C (velocity hr d hu) := by
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, r+d*t∈Ioo rLo rHi :=
    (show Continuous (fun z : ℝ => r+d*z) by fun_prop).continuousAt (isOpen_Ioo.mem_nhds (by simpa using hr))
  apply glue (cone_closed hu) _ (sectorVelocity r d u) _ (sector_velocity_lipschitz hr d hu)
  · intro x
    obtain ⟨i,j,l,m,hij,hl,hm,hx⟩ := frame_wedge_cover hu x
    exact ⟨⟨(i,j),hij⟩,l,m,hl,hm,by simpa [sideCone,sub_eq_add_neg] using hx⟩
  · intro s x hx
    have h : (fun t => (deformation hr d t hu).map x)=ᶠ[𝓝 0] (fun t => branch r (r+d*t) u s x) :=
      hnear.mono (fun t ht => local_branch hr ht hu s hx)
    exact h.deriv_eq

theorem velocity_zero {r : ℝ} (hr : r∈Ioo rLo rHi) (d : ℝ) {u : Fin 3→Plane}
    (hu : IsEquilateralFrame u) : velocity hr d hu 0=0 := by
  change deriv (fun t => radialMap _ _ (0:Plane)) 0=0
  simp [radialMap]

theorem velocity_estimates {r : ℝ} (hr : r∈Ioo rLo rHi) (d : ℝ) {u : Fin 3→Plane}
    (hu : IsEquilateralFrame u) : ∃ C : ℝ≥0, LipschitzWith C (velocity hr d hu) ∧
      (∀ x, ‖velocity hr d hu x‖≤(C:ℝ)*‖x‖) ∧ (∀ x, ‖fderiv ℝ (velocity hr d hu) x‖≤C) ∧
      ∀ᵐ x : Plane ∂volume, ContDiffAt ℝ ∞ (velocity hr d hu) x := by
  obtain ⟨C,hC⟩ := velocity_lipschitz hr d hu
  refine ⟨C,hC,fun x => by simpa only [velocity_zero hr d hu,dist_zero_right] using hC.dist_le_mul x 0,
    fun x => norm_fderiv_le_of_lipschitz ℝ hC,?_⟩
  filter_upwards [regular_ae hu] with x hx
  obtain ⟨s,hs⟩ := mem_iUnion.mp hx.1
  exact velocity_sector_smooth hr d hu s hs hx.2

end BlaschkeLebesgue.ActualVelocity

end

section

open Set Function MeasureTheory ContinuousLinearMap Metric Filter

open scoped ContDiff Convolution Topology Pointwise NNReal

open OMA.S_arxiv_2011_07244

namespace BlaschkeLebesgue.VelocityMollification

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def smooth (φ : ContDiffBump (0 : Plane)) (u : Plane → V) : Plane → V :=
  φ.normed volume ⋆[lsmul ℝ ℝ (E := V), volume] u

lemma contDiff_smooth (φ : ContDiffBump (0 : Plane)) {u : Plane → V} (hu : Continuous u) :
    ContDiff ℝ ∞ (smooth φ u) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hu.locallyIntegrable

theorem tsupport_smooth_subset (φ : ContDiffBump (0 : Plane)) (u : Plane → V) :
    tsupport (smooth φ u) ⊆ cthickening φ.rOut (tsupport u) := by
  apply closure_minimal _ isClosed_cthickening
  intro x hx
  obtain ⟨t, ht, y, hy, hsum⟩ := support_convolution_subset (L := lsmul ℝ ℝ (E := V)) hx
  rw [φ.support_normed_eq] at ht
  apply mem_cthickening_of_dist_le x y _ _ (subset_closure hy)
  have hnorm : ‖t‖ < φ.rOut := by simpa [mem_ball] using ht
  simpa [← hsum, dist_eq_norm] using hnorm.le

theorem lipschitz_smooth (φ : ContDiffBump (0 : Plane)) {u : Plane → V} {C : ℝ≥0}
    (h : LipschitzWith C u) : LipschitzWith C (smooth φ u) := by
  have hint : ConvolutionExists (φ.normed volume) u (lsmul ℝ ℝ (E := V)) volume :=
    φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
      (lsmul ℝ ℝ (E := V)) φ.integrable_normed.locallyIntegrable h.continuous
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [dist_eq_norm, smooth, convolution_def, convolution_def, ← integral_sub (hint x) (hint y)]
  calc
    _ ≤ ∫ t, ‖((lsmul ℝ ℝ (E := V)) (φ.normed volume t)) (u (x-t)) -
        ((lsmul ℝ ℝ (E := V)) (φ.normed volume t)) (u (y-t))‖ := by
      exact norm_integral_le_integral_norm
        (μ := volume) (fun t => (lsmul ℝ ℝ (E := V) (φ.normed volume t)) (u (x-t)) -
          (lsmul ℝ ℝ (E := V) (φ.normed volume t)) (u (y-t)))
    _ ≤ ∫ t, φ.normed volume t * (C * dist x y) := by
      apply integral_mono ((hint x).sub (hint y)).norm (φ.integrable_normed.mul_const _)
      intro t
      change ‖φ.normed volume t • u (x-t) - φ.normed volume t • u (y-t)‖ ≤ _
      rw [←smul_sub, norm_smul_of_nonneg (φ.nonneg_normed t)]
      apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed t)
      simpa [←dist_eq_norm] using h.dist_le_mul (x-t) (y-t)
    _ = _ := by rw [integral_mul_const, φ.integral_normed, one_mul]

lemma smooth_eventuallyEq {φ : ContDiffBump (0 : Plane)} {f g : Plane → V} {x : Plane}
    {r : ℝ} (he : EqOn f g (ball x r)) (hr : φ.rOut < r) :
    smooth φ f =ᶠ[𝓝 x] smooth φ g := by
  filter_upwards [ball_mem_nhds x (sub_pos.mpr hr)] with y hy
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ support (φ.normed volume)
  · rw [φ.support_normed_eq] at ht
    have hb : y-t ∈ ball x r := by
      apply (dist_triangle (y-t) y x).trans_lt
      have hd : dist (y - t) y = dist t 0 := by simp [dist_eq_norm]
      rw [hd]
      exact (add_lt_add ht hy).trans_eq (by ring)
    rw [he hb]
  · simp [notMem_support.mp ht]

theorem tendsto_fderiv_smooth [CompleteSpace V] {φ : ℕ → ContDiffBump (0 : Plane)}
    (hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0)) {f g : Plane → V} {x : Plane}
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (he : f =ᶠ[𝓝 x] g) :
    Tendsto (fun n => fderiv ℝ (smooth (φ n) f) x) atTop (𝓝 (fderiv ℝ f x)) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp he
  rw [he.fderiv_eq]
  apply Tendsto.congr' _ (ContDiffBump.convolution_tendsto_right_of_continuous
      (μ := volume) hφ (hg.continuous_fderiv one_ne_zero) x)
  filter_upwards [hφ.eventually_lt_const hr] with n hn
  rw [(smooth_eventuallyEq hball hn).fderiv_eq]
  have hd := (hc.hasFDerivAt_convolution_right (μ := volume) (lsmul ℝ ℝ (E := V))
    (φ n).integrable_normed.locallyIntegrable hg x).fderiv
  exact hd.symm

end BlaschkeLebesgue.VelocityMollification

end

section

open Set Filter Function MeasureTheory Metric Topology

open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.PairedArcWork

open BlaschkeLebesgue.AmbientCoefficients BlaschkeLebesgue.AmbientMotion

namespace BlaschkeLebesgue.FrontierMotion

noncomputable def fieldMotion (V : Plane → Plane) (h : ContDiff ℝ ∞ V) (hc : HasCompactSupport V) : SmoothMotion where
  map z := z.2+z.1 • V z.2
  smooth := contDiff_snd.add (contDiff_fst.smul (h.comp contDiff_snd))
  compact := tsupport V
  isCompact := hc
  fixed := fun t x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
  at_zero := by simp

theorem fieldMotion_velocity {V : Plane→Plane} (hs : ContDiff ℝ ∞ V) (hc : HasCompactSupport V) :
    (fieldMotion V hs hc).initialVelocity=V := by
  funext x
  apply (HexagonCoefficients.time_derivative ((fieldMotion V hs hc).smooth.contDiffAt)).unique
  simpa only [fieldMotion,id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const (V x)).const_add x

private theorem move_into {V : Plane→Plane} (hV : Continuous V) (hc : HasCompactSupport V) (U : Set Plane)
    (h : Disjoint (tsupport V) (frontier U)) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ x∈U, x+t • V x∈U := by
  let S := tsupport V ∩ closure U
  have hS : IsCompact S := hc.inter_right isClosed_closure
  have hs : S⊆interior U := by
    intro x hx
    by_contra hn
    exact Set.disjoint_left.mp h hx.1 ⟨hx.2,hn⟩
  obtain ⟨δ,hd,hinc⟩ := hS.exists_cthickening_subset_open isOpen_interior hs
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hV
  have ht : ∀ᶠ t : ℝ in 𝓝 0, ‖t‖*C<δ := by
    apply (continuous_norm.mul continuous_const).continuousAt.eventually_lt_const
    simpa only [Pi.mul_apply,norm_zero,zero_mul] using hd
  filter_upwards [ht] with t ht' x hx
  by_cases hxV : x∈tsupport V
  · apply interior_subset (hinc ?_)
    apply mem_cthickening_of_dist_le _ x _ _ (show x∈S from ⟨hxV,subset_closure hx⟩)
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul]
    exact (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)).trans ht'.le
  · simpa [image_eq_zero_of_notMem_tsupport hxV] using hx

theorem fieldMotion_stationary {K : Set Plane} {V : Plane→Plane} (hs : ContDiff ℝ ∞ V) (hc : HasCompactSupport V)
    (hd : Disjoint (tsupport V) (frontier K)) : Stationary K (fieldMotion V hs hc) := by
  have hh : Disjoint (tsupport V) (frontier Kᶜ) := by rwa [frontier_compl]
  filter_upwards [(fieldMotion V hs hc).exists_deformation,move_into hs.continuous hc K hd,
    move_into hs.continuous hc Kᶜ hh] with t ht h1 h2
  obtain ⟨T,he,hr⟩ := ht
  refine ⟨T,he,hr,subset_antisymm (image_subset_iff.mpr (fun x hx => ?_)) (fun y hy => ?_)⟩
  · rw [he]; exact h1 x hx
  · refine ⟨T.map.symm y,?_,T.map.apply_symm_apply _⟩
    by_contra ho
    have hbad := h2 _ ho
    have heq : T.map.symm y+t • V (T.map.symm y)=y := by
      simpa only [he,fieldMotion] using T.map.apply_symm_apply y
    exact hbad (by rw [heq]; exact hy)

theorem compact_germ {V : Plane→Plane} {x : Plane} (h : ContDiffAt ℝ 1 V x) :
    ∃ g : Plane→Plane, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ V=ᶠ[𝓝 x]g := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (h.eventually (by simp))
  obtain ⟨χ,hχ,hχc,hχs,hχ1,_⟩ := smooth_cutoff (isCompact_singleton (x := x)) isOpen_ball
    (singleton_subset_iff.mpr (mem_ball_self hr))
  let g := fun y => χ y • V y
  have hgs : support g ⊆ support χ := fun y hy hn => hy (by simp [g,show χ y=0 from hn])
  refine ⟨g,contDiff_iff_contDiffAt.mpr (fun y => ?_),hχc.mono hgs,?_⟩
  · by_cases hy : y∈tsupport χ
    · exact ((hχ.of_le (by simp)).contDiffAt).smul (hball (hχs hy))
    · apply (contDiffAt_const (c := (0:Plane))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy] with z hz
      simp [g,image_eq_zero_of_notMem_tsupport hz]
  · filter_upwards [hχ1 x (mem_singleton _)] with y hy
    change V y=χ y • V y; rw [hy,one_smul]

end BlaschkeLebesgue.FrontierMotion

end

section

open Set Filter Function MeasureTheory Metric Topology

open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.VelocityMollification

open BlaschkeLebesgue.ExchangeTests BlaschkeLebesgue.GroundStateConvexity

namespace BlaschkeLebesgue.FrontierMotion

private theorem stress_limit_on_body {p C : ℝ} (hp : 0<p) (lam : ℝ) {K : Set Plane} (hK : IsCompact K)
    {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ} (hz : ZeroTraceTrial K p u G) (hu : Measurable u) (hG : Measurable G)
    {A : ℕ→Plane→StressWork.Operator} {D : Plane→StressWork.Operator} (hmA : ∀ i, Measurable (A i))
    (hmD : Measurable D) (hC : 0≤C) (hb : ∀ i x, ‖A i x‖≤C) (hD : ∀ x, ‖D x‖≤C)
    (ht : ∀ᵐ x, x∈K → Tendsto (fun i => A i x) atTop (𝓝 (D x))) :
    Tendsto (fun i => stressWork p lam u G (A i)) atTop (𝓝 (stressWork p lam u G D)) := by
  have hA' i : StressWork.Bounded (A i) := ⟨hmA i,C,hC,.of_forall (hb i)⟩
  have hD' : StressWork.Bounded D := ⟨hmD,C,hC,.of_forall hD⟩
  have hEq {J : Plane→StressWork.Operator} (hJ : StressWork.Bounded J) :=
    StressWork.integral_density hp lam hu hG hz.1 hz.2.1 hJ
  simp only [hEq (hA' _),hEq hD']
  let d := StressWork.coeff p lam
  have hd : 0≤d := StressWork.coeff_nonneg hp.le lam
  let g (x : Plane) := ‖G x‖^p+|u x|^p
  have hgi : Integrable g := by
    have hm : Integrable (fun x => |u x|^p) := by simpa only [Real.norm_eq_abs] using energy_integrable hp hz.1
    exact (energy_integrable hp hz.2.1).add hm
  apply tendsto_integral_of_dominated_convergence (fun x => (d*g x)*C)
    (fun i => (StressWork.integrable_density hp lam hu hG hz.1 hz.2.1 (hA' i)).1) ((hgi.const_mul d).mul_const C)
  · intro i
    filter_upwards with x
    exact (StressWork.density_bound hp lam _ _ _).trans (mul_le_mul_of_nonneg_left (hb i x)
      (mul_nonneg hd (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))))
  · filter_upwards [ht,hz.vanishes hK hp] with x hx ho
    by_cases hxs : x∈K
    · exact ((StressWork.density p lam (u x) (G x)).continuous_of_finiteDimensional.tendsto _).comp (hx hxs)
    · obtain ⟨h0,h0'⟩ := ho (fun h => hxs (interior_subset h))
      have hzero (J : StressWork.Operator) : StressWork.density p lam (u x) (G x) J=0 := by
        have hh := StressWork.density_bound hp lam (u x) (G x) J
        rw [h0,h0',norm_zero,abs_zero,Real.zero_rpow hp.ne',add_zero,mul_zero,zero_mul] at hh
        rw [h0,h0']
        exact norm_le_zero_iff.mp hh
      simp only [hzero,tendsto_const_nhds]

theorem interior_stress_zero {K : Set Plane} (hK : IsCompact K) (hcv : Convex ℝ K)
    (hin : (interior K).Nonempty) {p : ℝ} (hp : 1<p)
    {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ} (hz : ZeroTraceTrial K p u G) (hu : Measurable u) (hG : Measurable G)
    (hmin : signedEnergy p (firstEigenvalue K p) u G=0)
    {V : Plane→Plane} {C : ℝ≥0} (hV : LipschitzWith C V) (hc : HasCompactSupport V)
    (hsep : Disjoint (tsupport V) (frontier K)) (hr : ∀ᵐ x, x∈K → ContDiffAt ℝ 1 V x) :
    stressWork p (firstEigenvalue K p) u G (fderiv ℝ V)=0 := by
  have hs : tsupport V⊆(frontier K)ᶜ := Set.disjoint_left.mp hsep
  obtain ⟨δ,hd,hδ⟩ := hc.exists_cthickening_subset_open isClosed_frontier.isOpen_compl hs
  let d (i : ℕ) := δ*(1/((i:ℝ)+1))
  have hdpos (i : ℕ) : 0<d i := by dsimp [d]; positivity
  have hdle (i : ℕ) : d i≤δ := by
    apply mul_le_of_le_one_right hd.le
    rw [div_le_one (by positivity : 0<(i:ℝ)+1)]
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have hdlim : Tendsto d atTop (𝓝 0) := by
    simpa only [d,mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ
  let φ (i : ℕ) : ContDiffBump (0:Plane) := ⟨d i/2,d i,half_pos (hdpos i),half_lt_self (hdpos i)⟩
  let W (i : ℕ) := smooth (φ i) V
  have hlim : Tendsto (fun i => (φ i).rOut) atTop (𝓝 0) := hdlim
  have hW (i) : ContDiff ℝ ∞ (W i) := contDiff_smooth (φ i) hV.continuous
  have hsW i : tsupport (W i) ⊆ cthickening δ (tsupport V) :=
    (tsupport_smooth_subset (φ i) V).trans (cthickening_mono (hdle i) _)
  have hcW i : HasCompactSupport (W i) := (hc.cthickening (r := δ)).of_isClosed_subset (isClosed_tsupport _) (hsW i)
  have hstat (i : ℕ) : stressWork p (firstEigenvalue K p) u G (fderiv ℝ (W i))=0 := by
    have hdis : Disjoint (tsupport (W i)) (frontier K) := Set.disjoint_left.mpr (hsW i |>.trans hδ)
    have hZ := stationary_work (fieldMotion (W i) (hW i) (hcW i)) hK hcv hin (fieldMotion_stationary (hW i) (hcW i) hdis) hp hz hu hmin
    rwa [fieldMotion_velocity] at hZ
  have hder : ∀ᵐ x, x∈K → Tendsto (fun i => fderiv ℝ (W i) x) atTop (𝓝 (fderiv ℝ V x)) := by
    filter_upwards [hr] with x hx h
    obtain ⟨g,hg,hgc,he⟩ := compact_germ (hx h)
    exact tendsto_fderiv_smooth hlim hg hgc he
  have ht := stress_limit_on_body (zero_lt_one.trans hp) (firstEigenvalue K p) hK hz hu hG
    (fun i => measurable_fderiv ℝ (W i)) (measurable_fderiv ℝ V) C.coe_nonneg
    (fun i _ => norm_fderiv_le_of_lipschitz ℝ (lipschitz_smooth (φ i) hV))
    (fun _ => norm_fderiv_le_of_lipschitz ℝ hV) hder
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun i => (hstat i).symm)

end BlaschkeLebesgue.FrontierMotion

end

section

open Set Function Filter MeasureTheory Metric Topology

open scoped ENNReal NNReal ContDiff RealInnerProductSpace BigOperators

open OMA.S_arxiv_2011_07244 BlaschkeLebesgue.GroundStateConvexity

namespace BlaschkeLebesgue.ShapeVariation.StressWork

open BlaschkeLebesgue.CornerCutoffs

theorem difference_on_balls {p : ℝ} (hp : 0<p) (lam : ℝ) {u : Plane→ℝ} {G : Plane → Covector}
    (hu : Measurable u) (hg : Measurable G)
    (hm : MemLp u (ENNReal.ofReal p) volume) (hgm : MemLp G (ENNReal.ofReal p) volume)
    (P : Finset Plane) (d : ℝ) {A B : Plane→Operator} (hA : Bounded A) (hB : Bounded B)
    {L : ℝ} (hL : 0≤L) (hgap : ∀ᵐ x,‖A x-B x‖≤L ∧ (¬(∃ z∈P,x∈ball z d) → A x=B x)) :
    |stressWork p lam u G A-stressWork p lam u G B| ≤
      (coeff p lam*L) * ∑ z∈P, ∫ x in ball z d, (‖G x‖^p+|u x|^p) := by
  classical
  let q (x : Plane) := ‖G x‖^p+|u x|^p
  have hq (x : Plane) : 0≤q x := add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hqi : Integrable q := (energy_integrable hp hgm).add (by simpa only [Real.norm_eq_abs] using energy_integrable hp hm)
  let W (z : Plane) := (ball z d).indicator q
  have hW (z x : Plane) : 0≤W z x := indicator_nonneg (fun y _ => hq y) x
  have hi (z : Plane) : Integrable (W z) := hqi.indicator measurableSet_ball
  have hC := coeff_nonneg hp.le lam
  let f (x : Plane) := density p lam (u x) (G x) (A x)-density p lam (u x) (G x) (B x)
  have hf : Integrable f := (integrable_density hp lam hu hg hm hgm hA).sub (integrable_density hp lam hu hg hm hgm hB)
  rw [integral_density hp lam hu hg hm hgm hA,integral_density hp lam hu hg hm hgm hB,
    ←integral_sub (integrable_density hp lam hu hg hm hgm hA) (integrable_density hp lam hu hg hm hgm hB)]
  change ‖∫ x, f x‖ ≤ _
  apply (norm_integral_le_integral_norm f).trans
  calc
    _ ≤ ∫ x, (coeff p lam*L)*(∑ z∈P, W z x) := by
      apply integral_mono_ae hf.norm ((integrable_finsetSum P (fun z _ => hi z)).const_mul _)
      filter_upwards [hgap] with x hx
      by_cases hs : ∃ z∈P,x∈ball z d
      · obtain ⟨z,hz,hx'⟩ := hs
        have hsum : q x ≤ ∑ z∈P,W z x := by
          have h := Finset.single_le_sum (s := P) (f := fun z => W z x) (fun i _ => hW i x) hz
          rwa [show W z x=q x from indicator_of_mem hx' _] at h
        change ‖density p lam (u x) (G x) (A x)-density p lam (u x) (G x) (B x)‖≤_
        rw [←map_sub]
        apply (density_bound hp lam _ _ _).trans
        calc
          _ ≤ coeff p lam*q x*L := mul_le_mul_of_nonneg_left hx.1 (mul_nonneg hC (hq x))
          _ = (coeff p lam*L)*q x := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hsum (mul_nonneg hC hL)
      · have h0 : f x=0 := by simp [f,hx.2 hs]
        rw [h0,norm_zero]
        exact mul_nonneg (mul_nonneg hC hL) (Finset.sum_nonneg fun z _ => hW z x)
    _ = _ := by
      rw [integral_const_mul,integral_finsetSum _ (fun z _ => hi z)]
      simp only [W,integral_indicator measurableSet_ball,q]

private theorem trim_bounds_on_derivative (P : Finset Plane) {δ C N V : ℝ} (hd : 0<δ) (hd1 : δ≤1)
    (hC : 0≤C) (hN : 0≤N) (hV : 0≤V) (hc : ∀ x, ‖fderiv ℝ (trim P δ) x‖≤C/δ)
    {Z : Plane→Plane} (hdZ : ∀ᵐ x, DifferentiableAt ℝ Z x)
    (hDZ : ∀ᵐ x, ‖fderiv ℝ Z x‖≤N) (hZ : ∀ᵐ x, (∃ z∈P,x∈ball z 3) → ‖Z x‖≤V) :
    let A := fderiv ℝ (fun x => trim P δ x • Z x)
    let B := fderiv ℝ Z
    let L := (2*N+C*V)/δ
    ∀ᵐ x, ‖A x-B x‖≤L ∧ (¬(∃ z∈P,x∈ball z (3*δ)) → A x=B x) := by
  filter_upwards [hdZ,hDZ,hZ] with x hdz hD hv
  let χ := trim P δ
  have hcχ := (trim_smooth P δ).differentiable (by simp) x
  change ‖fderiv ℝ (fun y => χ y • Z y) x-fderiv ℝ Z x‖≤_ ∧ _
  have hdf := fderiv_fun_smul hcχ hdz
  change fderiv ℝ (fun y => χ y • Z y) x=χ x • fderiv ℝ Z x+(fderiv ℝ χ x).smulRight (Z x) at hdf
  have heq (hy : ¬∃ z∈P,x∈ball z (3*δ)) : fderiv ℝ (fun y => χ y • Z y) x=fderiv ℝ Z x := by
    have hx1 : χ x=1 := trim_one hd (fun z hz => by
      have h := show ¬dist x z<3*δ from fun h => hy ⟨z,hz,h⟩
      linarith [le_of_not_gt h])
    have h0 : fderiv ℝ χ x=0 := IsLocalMax.fderiv_eq_zero (.of_forall fun y => hx1 ▸ (trim_bounds P δ y).2)
    simp [hdf,hx1,h0]
  refine ⟨?_,heq⟩
  by_cases hx : ∃ z∈P,x∈ball z (3*δ)
  · obtain ⟨z,hz,hxz⟩ := hx
    have hv' := hv ⟨z,hz,ball_subset_ball (by linarith : 3*δ≤3) hxz⟩
    have hc0 := trim_bounds P δ x
    have hs : ‖χ x • fderiv ℝ Z x‖≤N := by
      rw [norm_smul,Real.norm_of_nonneg hc0.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc0.2).trans hD
    have hr : ‖(fderiv ℝ χ x).smulRight (Z x)‖≤C/δ*V := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul (hc x) hv' (norm_nonneg _) (div_nonneg hC hd.le)
    rw [hdf]
    apply (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans _)
    change _≤(2*N+C*V)/δ
    have hsmall : (2*N)*δ≤2*N := mul_le_of_le_one_right (by positivity) hd1
    have : N+C/δ*V+N≤(2*N+C*V)/δ := by
      calc
        _ = (2*N*δ+C*V)/δ := by field_simp; ring
        _ ≤ _ := div_le_div_of_nonneg_right (add_le_add hsmall le_rfl) hd.le
    linarith only [hs,hr,hD,this]
  · rw [heq hx,sub_self,norm_zero]
    exact div_nonneg (add_nonneg (by positivity) (mul_nonneg hC hV)) hd.le

theorem work_trim_limit {p : ℝ} (hp : 0<p) (lam : ℝ) {u : Plane→ℝ} {G : Plane → Covector}
    (hu : Measurable u) (hg : Measurable G)
    (hm : MemLp u (ENNReal.ofReal p) volume) (hgm : MemLp G (ENNReal.ofReal p) volume)
    (P : Finset Plane) {Z : Plane→Plane} (hdZ : ∀ᵐ x, DifferentiableAt ℝ Z x)
    {N V E : ℝ} (hN : 0≤N) (hV : 0≤V)
    (hDZ : ∀ᵐ x, ‖fderiv ℝ Z x‖≤N) (hZ : ∀ᵐ x, (∃ z∈P,x∈ball z 3) → ‖Z x‖≤V)
    (hE : ∀ z∈P, ∀ d : ℝ, 0<d → (∫ x in ball z d, (‖G x‖^p+|u x|^p))≤E*d^2)
    {δ : ℕ→ℝ} (hδ : ∀ i, 0<δ i) (hlim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun i => stressWork p lam u G (fderiv ℝ (fun x => trim P (δ i) x • Z x))) atTop
      (𝓝 (stressWork p lam u G (fderiv ℝ Z))) := by
  let B := fderiv ℝ Z
  have hB : Bounded B := ⟨measurable_fderiv ℝ _,N,hN,hDZ⟩
  obtain ⟨C,hC,hder⟩ := trim_derivative_bound P
  let M := 2*N+C*V
  have hM : 0≤M := add_nonneg (by positivity) (mul_nonneg hC hV)
  let Q := coeff p lam*M*P.card*E*9
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero_norm' _ (show Tendsto (fun i => Q*δ i) atTop (𝓝 0) by simpa using hlim.const_mul Q)
  filter_upwards [hlim.eventually_lt_const (zero_lt_one' ℝ)] with i hi
  let d := δ i
  have hd : 0<d := hδ i
  let A := fderiv ℝ (fun x => trim P d x • Z x)
  have hgap := trim_bounds_on_derivative P hd hi.le hC hN hV (hder d hd) hdZ hDZ hZ
  have hA : Bounded A := by
    refine ⟨measurable_fderiv ℝ _,M/d+N,add_nonneg (div_nonneg hM hd.le) hN,?_⟩
    filter_upwards [hgap,hDZ] with x hx hx'
    exact (norm_le_norm_sub_add (A x) (B x)).trans (add_le_add hx.1 hx')
  have h := difference_on_balls hp lam hu hg hm hgm P (3*d) hA hB (div_nonneg hM hd.le) hgap
  have he : (∑ z∈P,∫ x in ball z (3*d), (‖G x‖^p+|u x|^p)) ≤ P.card*(E*(3*d)^2) := by
    calc _ ≤ ∑ _z∈P, E*(3*d)^2 := Finset.sum_le_sum fun z hz => hE z hz (3*d) (by positivity)
         _ = _ := by simp
  rw [Real.norm_of_nonneg (norm_nonneg _),Real.norm_eq_abs]
  apply h.trans ((mul_le_mul_of_nonneg_left he (mul_nonneg (coeff_nonneg hp.le lam) (div_nonneg hM hd.le))).trans_eq _)
  dsimp [Q]
  field_simp
  ring

end BlaschkeLebesgue.ShapeVariation.StressWork

end

section

open Set Function Filter MeasureTheory Metric Topology

open scoped ENNReal NNReal ContDiff RealInnerProductSpace BigOperators

open OMA.S_arxiv_2011_07244 BlaschkeLebesgue.CornerCutoffs BlaschkeLebesgue.FrontierMotion

namespace BlaschkeLebesgue.ShapeVariation.StressWork

private theorem compact_scalar_lipschitz {φ : Plane→ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {V : Plane→Plane} {C : ℝ≥0} (hV : LipschitzWith C V) :
    ∃ L, LipschitzWith L (fun x => φ x • V x) := by
  obtain ⟨S,hS⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hφ (by simp)
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuous hφ.continuous
  obtain ⟨N,hN⟩ := hc.exists_bound_of_continuousOn hV.continuous.continuousOn
  let B := max 0 N
  let D := S*B+M*C
  have hB : 0≤B := le_max_left ..
  have hM' : 0≤M := (norm_nonneg _).trans (hM 0)
  have hD : 0≤D := add_nonneg (mul_nonneg S.coe_nonneg hB) (mul_nonneg hM' C.coe_nonneg)
  have hleft (x y : Plane) (hx : φ x≠0) :
      ‖φ x • V x-φ y • V y‖ ≤ D*dist x y := by
    have hb : ‖V x‖≤B := (hN _ (subset_tsupport φ hx)).trans (le_max_right ..)
    have he : φ x • V x-φ y • V y=(φ x-φ y) • V x+φ y • (V x-V y) := by module
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,←dist_eq_norm,←dist_eq_norm]
    calc
      _ ≤ (S*dist x y)*B+M*(C*dist x y) := add_le_add
        (mul_le_mul (hS.dist_le_mul ..) hb (norm_nonneg _) (by positivity))
        (mul_le_mul (hM y) (hV.dist_le_mul ..) dist_nonneg hM')
      _ = _ := by dsimp [D]; ring
  refine ⟨⟨D,hD⟩,?_⟩
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  change dist (φ x • V x) (φ y • V y)≤D*dist x y
  by_cases hx : φ x=0
  · by_cases hy : φ y=0
    · simpa only [hx,hy,zero_smul,dist_self] using mul_nonneg hD (dist_nonneg (x := x) (y := y))
    · simpa only [←dist_eq_norm,dist_comm y x,dist_comm (φ y • V y) (φ x • V x)] using hleft y x hy
  · simpa only [←dist_eq_norm] using hleft x y hx

private theorem agree_on_body {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 0<p) (lam : ℝ)
    {u : Plane→ℝ} {G : Plane → Covector} (hz : ZeroTraceTrial K p u G)
    {A B : Plane→Operator} (h : ∀ x∈K, A x=B x) : stressWork p lam u G A=stressWork p lam u G B := by
  unfold stressWork
  apply congrArg₂ (fun a b : ℝ => a-lam*b)
  · apply integral_congr_ae
    filter_upwards [hz.vanishes hK hp] with x hx
    by_cases hxs : x∈K
    · simp only [h x hxs]
    · obtain ⟨_,hg⟩ := hx (fun hi => hxs (interior_subset hi))
      simp [hg,Real.zero_rpow hp.ne']
  · apply integral_congr_ae
    filter_upwards [hz.vanishes hK hp] with x hx
    by_cases hxs : x∈K
    · simp only [h x hxs]
    · obtain ⟨hu,_⟩ := hx (fun hi => hxs (interior_subset hi))
      simp [hu,Real.zero_rpow hp.ne']

private theorem lipschitz_bound {V : Plane→Plane} {C : ℝ≥0} (hV : LipschitzWith C V) :
    Bounded (fderiv ℝ V) :=
  ⟨measurable_fderiv ℝ _,C,C.coe_nonneg,.of_forall fun _ => norm_fderiv_le_of_lipschitz ℝ hV⟩

private theorem one_trim {K : Set Plane} (hK : IsCompact K) (hcv : Convex ℝ K) (hin : (interior K).Nonempty)
    {p : ℝ} (hp : 1<p) {u : Plane→ℝ} {G : Plane → Covector} (hz : ZeroTraceTrial K p u G)
    (hu : Measurable u) (hg : Measurable G) (hmin : signedEnergy p (firstEigenvalue K p) u G=0)
    (P : Finset Plane) (δ : ℝ) {V : Plane→Plane} {C : ℝ≥0} (hV : LipschitzWith C V)
    (hreg : ∀ᵐ x, ContDiffAt ℝ 1 V x) {W : Plane→Plane} (hW : ContDiff ℝ ∞ W) (hcW : HasCompactSupport W)
    (hpart : ∀ x∈frontier K, W=ᶠ[𝓝 x] (fun y => trim P δ y • V y)) :
    stressWork p (firstEigenvalue K p) u G (fderiv ℝ (fun x => trim P δ x • V x)) =
      stressWork p (firstEigenvalue K p) u G (fderiv ℝ W) := by
  let lam := firstEigenvalue K p
  obtain ⟨θ,hθ,hθc,_,h1,_⟩ := smooth_cutoff hK isOpen_univ (subset_univ K)
  let φ := fun x => θ x*trim P δ x
  have hφ : ContDiff ℝ ∞ φ := hθ.mul (trim_smooth P δ)
  have hcφ : HasCompactSupport φ := hθc.mul_right
  let Y := fun x => φ x • V x
  let J := Y-W
  obtain ⟨L,hY⟩ := compact_scalar_lipschitz hφ hcφ hV
  have hcY : HasCompactSupport Y := hcφ.smul_right
  obtain ⟨N,hWV⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcW hW (by simp)
  have hJ : LipschitzWith (L+N) J := hY.sub hWV
  have hcJ : HasCompactSupport J := hcY.sub hcW
  have hYeq (x : Plane) (hx : x∈K) : Y=ᶠ[𝓝 x] (fun y => trim P δ y • V y) := by
    filter_upwards [h1 x hx] with y hy; simp only [Y,φ,hy,one_mul]
  have hsep : Disjoint (tsupport J) (frontier K) := by
    apply Set.disjoint_left.mpr
    intro x hx hF
    have hzero : ∀ᶠ y in 𝓝 x,J y=0 := by
      filter_upwards [hYeq x (hK.isClosed.frontier_subset hF),hpart x hF] with y hy hw
      simp only [J,Pi.sub_apply,hy,hw,sub_self]
    exact (mem_closure_iff_frequently.mp hx) (hzero.mono fun _ hy hbad => hbad hy)
  have hJr : ∀ᵐ x, ContDiffAt ℝ 1 J x := hreg.mono fun _ hx =>
    ((hφ.of_le (by simp)).contDiffAt.smul hx).sub (hW.of_le (by simp)).contDiffAt
  have hstat := interior_stress_zero hK hcv hin hp hz hu hg hmin hJ hcJ hsep (hJr.mono fun _ hx _ => hx)
  have hD : fderiv ℝ Y =ᵐ[volume] (fderiv ℝ J+fderiv ℝ W) := by
    filter_upwards [hreg] with x hx
    have hh := fderiv_sub ((hφ.differentiable (by simp) x).smul hx.differentiableAt_one) (hW.differentiable (by simp) x)
    change fderiv ℝ Y x=fderiv ℝ (Y-W) x+fderiv ℝ W x
    change fderiv ℝ (Y-W) x=fderiv ℝ Y x-fderiv ℝ W x at hh
    rw [hh,sub_add_cancel]
  calc
    _ = stressWork p lam u G (fderiv ℝ Y) := agree_on_body hK (zero_lt_one.trans hp) _ hz (fun x hx => (hYeq x hx).fderiv_eq.symm)
    _ = _ := by rw [congr_ae p lam u G hD,add (zero_lt_one.trans hp) lam hu hg hz.1 hz.2.1 (lipschitz_bound hJ) (lipschitz_bound hWV),hstat,zero_add]

theorem global_work_nonpos {ι : Type*} [Fintype ι] {K : Set Plane} (hK : IsCompact K)
    (hcv : Convex ℝ K) (hin : (interior K).Nonempty) {p : ℝ} (hp : 1<p)
    {u : Plane→ℝ} {G : Plane → Covector} (hz : ZeroTraceTrial K p u G) (hu : Measurable u) (hg : Measurable G)
    (hmin : signedEnergy p (firstEigenvalue K p) u G=0) (P : Finset Plane)
    {V : Plane→Plane} {C : ℝ≥0} (hV : LipschitzWith C V) (hreg : ∀ᵐ x, ContDiffAt ℝ 1 V x)
    {E : ℝ} (hE : ∀ z∈P, ∀ d : ℝ, 0<d → (∫ x in ball z d, (‖G x‖^p+|u x|^p))≤E*d^2)
    (hpart : ∃ᶠ δ : ℝ in 𝓝[>] 0, ∃ W : ι→Plane→Plane,
      (∀ i, ContDiff ℝ ∞ (W i) ∧ HasCompactSupport (W i) ∧
        stressWork p (firstEigenvalue K p) u G (fderiv ℝ (W i))≤0) ∧
      ∀ x∈frontier K, (fun y => ∑ i,W i y)=ᶠ[𝓝 x] (fun y => trim P δ y • V y)) :
    stressWork p (firstEigenvalue K p) u G (fderiv ℝ V)≤0 := by
  classical
  let lam := firstEigenvalue K p
  have hfre := hpart.and_eventually (self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0))
  obtain ⟨δ,hlim,hall⟩ := exists_seq_forall_of_frequently hfre
  have hd (i : ℕ) : 0<δ i := (hall i).2
  have hδ := hlim.mono_right nhdsWithin_le_nhds
  have hcomp := P.finite_toSet.isCompact.cthickening (r := 3)
  obtain ⟨D,hD⟩ := hcomp.exists_bound_of_continuousOn hV.continuous.continuousOn
  have hVB : ∀ᵐ x, (∃ z∈P,x∈ball z 3) → ‖V x‖≤ max 0 D := .of_forall fun x hx => by
    obtain ⟨z,hz,hd⟩ := hx
    exact (hD x (mem_cthickening_of_dist_le x z 3 (P : Set Plane) hz (mem_ball.mp hd).le)).trans (le_max_right ..)
  have ht := work_trim_limit (zero_lt_one.trans hp) lam hu hg hz.1 hz.2.1 P
    (hreg.mono fun _ hx => hx.differentiableAt_one) C.coe_nonneg (le_max_left 0 D)
    (.of_forall fun _ => norm_fderiv_le_of_lipschitz ℝ hV) hVB hE hd hδ
  apply le_of_tendsto ht (.of_forall fun j => ?_)
  obtain ⟨W,hW,hw⟩ := (hall j).1
  let Y := ∑ i,W i
  have hY : Y=fun x => ∑ i,W i x := by funext x; simp only [Y,Finset.sum_apply]
  have hs : ContDiff ℝ ∞ Y := hY ▸ ContDiff.sum (fun i _ => (hW i).1)
  have hc : HasCompactSupport Y := by
    change HasCompactSupport (∑ i, W i)
    exact HasCompactSupport.finset_sum (fun i _ => (hW i).2.1)
  have hDsum : fderiv ℝ Y = ∑ i,fderiv ℝ (W i) := by
    funext x
    simp only [Y,fderiv_sum (fun i _ => (hW i).1.differentiable (by simp) x),Finset.sum_apply]
  rw [one_trim hK hcv hin hp hz hu hg hmin P (δ j) hV hreg hs hc (by simpa only [hY] using hw),hDsum,sum _ (zero_lt_one.trans hp) lam hu hg hz.1 hz.2.1
    (fun i _ => Bounded.smooth (hW i).1 (hW i).2.1)]
  exact Finset.sum_nonpos (fun i _ => (hW i).2.2)

end BlaschkeLebesgue.ShapeVariation.StressWork

end

section

open Set Metric Filter MeasureTheory

open scoped Topology ContDiff

open OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.MixedBoundaryTests BlaschkeLebesgue.Caps

open BlaschkeLebesgue.HexagonShapeBound BlaschkeLebesgue.HexagonCoefficients BlaschkeLebesgue.HexagonStressTensor

open BlaschkeLebesgue.CircularSectors BlaschkeLebesgue.CircularHexagons BlaschkeLebesgue.ArcTrimming

open BlaschkeLebesgue.LocalDiskWork BlaschkeLebesgue.ReflectedBoundaryStress BlaschkeLebesgue.ActualVelocity

open BlaschkeLebesgue.GroundStateConvexity

namespace BlaschkeLebesgue.HexagonGroundControl

theorem right_slope_of_patch_order {r p : ℝ} (hr : r∈Ioo rLo rHi) {a : Fin 3→Plane}
    (ha : IsEquilateralFrame a) (hp : 1<p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} {M : ℝ}
    (hu : Measurable u) (hG : Measurable G) (hb : ∀ᵐ x, u x∈Icc 0 M)
    (hz : ZeroTraceTrial (circularHexagon r a) p u G) (hmass : energy p volume u=1)
    (henergy : energy p volume G=firstEigenvalue (circularHexagon r a) p)
    (hord : ∀ s : Side, ∀ᵐ x, x∈patch r a s → dist x ((-r) • a s.val.2)≤dist x ((1-r) • a s.val.1) →
      u (sideReflection r a s x)≤u x) (ε : ℝ) (hε : 0<ε) :
    ∃ᶠ z in 𝓝[>] r, slope (fun t => firstEigenvalue (circularHexagon t a) p) r z < ε := by
  let K := circularHexagon r a
  have hgeom := BlaschkeLebesgue.RadialDeformation.hexagon_gaugeBody hr.1.le hr.2.le ha
  have hK : IsCompact K := (isCompact_closedBall (0:Plane) 1).of_isClosed_subset hgeom.closed hgeom.outer
  have hi : (interior K).Nonempty := ⟨0,mem_interior_iff_mem_nhds.mpr hgeom.zero_nhds⟩
  obtain ⟨_,hgd,hmin,hcorn,hpart⟩ := ground_control_of_patch_order hr ha hp hu hG hb hz hmass henergy hord
  obtain ⟨d,hd,hw⟩ := exists_window hr
  obtain ⟨_,hL,_,_,hreg⟩ := velocity_estimates hr d ha
  have hZ := StressWork.global_work_nonpos hK hgeom.convex hi hp hz hu hG hmin (marked r a)
    hL (hreg.mono fun _ h => h.of_le (by simp)) hcorn (hpart d hd).frequently
  have hbulk : bulkStress hr d ha p u G≤0 := by
    rw [bulkStress_eq_geometric]
    exact hZ
  exact ((upper_slope_of_ground_data hr hd hw ha hp hgd ε hε).mono fun z hx =>
    hx.trans_le (by linarith [div_nonpos_of_nonpos_of_nonneg hbulk hd.le])).frequently

end BlaschkeLebesgue.HexagonGroundControl

namespace BlaschkeLebesgue.CompleteH2

theorem H2_proved : H2 := by
  apply BlaschkeLebesgue.HexagonContinuity.H2_of_hexagon_right_slopes
  intro a ha p hp r hr
  obtain ⟨u,G,M,hu,hG,hb,hz,hmass,henergy,horder⟩ :=
    Cell.exists_ordered_hexagon_state hr.1.le hr.2.le ha hp
  have hpatch (s : Side) := Cell.order_on_patch hr.1.le hr.2.le ha s (zero_lt_one.trans hp) hz (horder s)
  exact BlaschkeLebesgue.HexagonGroundControl.right_slope_of_patch_order hr ha hp hu hG hb hz hmass henergy hpatch

end BlaschkeLebesgue.CompleteH2

end

section

theorem BlaschkeLebesgue.full_comparison : type_of% @OMA.S_arxiv_2011_07244.main :=
  OMA.R_arxiv_2011_07244_R1.main BlaschkeLebesgue.CompleteH1.H1_proved BlaschkeLebesgue.CompleteH2.H2_proved

end

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_07244.main :=
  BlaschkeLebesgue.full_comparison
