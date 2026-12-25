import OMAReductions.R_wp_chern_s_conjecture_affine_geometry_R1

-- Credit: @LuciaZhang9
-- Invariant-plane Euler localization via finite affine covers and a chain trace.

-- H1Homology
section

-- Credit: @longvvy
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/330668
-- Adapted from the merged odd-dimensional proof, blob e76ba37a0733465de1ceefc97ac5f2b1781a4647.
-- Homology, good cover geometry, the rational bridge and dimension vanishing.
-- The small-mesh existence lemma and the Euler sum calculation are in H1GoodCover.
open scoped BigOperators
namespace ChernOdd
private lemma _sCM {α : Type*} {s t : Set α} (h : s ⊆ t) : tᶜ ⊆ sᶜ := Set.compl_subset_compl.mpr h
private lemma _sSM {α : Type*} {a : α} {s : Set α} (h : a ∈ s) : {a} ⊆ s := Set.singleton_subset_iff.mpr h
private lemma _sUL {α : Type*} {s t : Set α} : s ⊆ s ∪ t := Set.subset_union_left
private lemma _sUR {α : Type*} {s t : Set α} : t ⊆ s ∪ t := Set.subset_union_right
private lemma _iSL {α : Type*} {s t : Set α} : s ∩ t ⊆ s := Set.inter_subset_left
private lemma _iSR {α : Type*} {s t : Set α} : s ∩ t ⊆ t := Set.inter_subset_right
private lemma _iSI {α : Type*} {s₁ s₂ t₁ t₂ : Set α} (h₁ : s₁ ⊆ t₁) (h₂ : s₂ ⊆ t₂) : s₁ ∩ s₂ ⊆ t₁ ∩ t₂ := Set.inter_subset_inter h₁ h₂
private lemma _fMS {α M : Type*} [Zero M] {f : α →₀ M} {a : α} (h : a ∈ f.support) : f a ≠ 0 := Finsupp.mem_support_iff.mp h
private lemma _lCF {R M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N] {f g : M →ₗ[R] N} (h : f = g) (x : M) : f x = g x := LinearMap.congr_fun h x
private lemma _sAM {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (p : Submodule R M) {x y : M} (hx : x ∈ p) (hy : y ∈ p) : x + y ∈ p := p.add_mem hx hy
structure Cpx (R:Type) [CommRing R] where
 obj : ℕ → Type
 [add:∀ n,AddCommGroup (obj n)]
 [mod:∀ n,Module R (obj n)]
 d:∀ n,obj (n+1) →ₗ[R] obj n
 dd:∀ n,(d n).comp (d (n+1))=0
instance {R : Type} [CommRing R] (C : Cpx R) (n : ℕ) : AddCommGroup (C.obj n) := C.add n
instance {R : Type} [CommRing R] (C : Cpx R) (n : ℕ) : Module R (C.obj n) := C.mod n
namespace Cpx
variable {R : Type} [CommRing R]
lemma d_d (C:Cpx R) (n : ℕ) (x:C.obj (n+2)):C.d n (C.d (n+1) x)=0 :=
 _lCF (C.dd n) x
def Z (C:Cpx R):∀ n,Submodule R (C.obj n)
 | 0 => ⊤
 | k+1=>LinearMap.ker (C.d k)
def B (C:Cpx R) (n : ℕ):Submodule R (C.obj n) :=
 LinearMap.range (C.d n)
lemma B_le_Z (C:Cpx R):∀ n,C.B n ≤ C.Z n
 | 0=>le_top
 | k+1=>by
   rintro _ ⟨x,rfl⟩
   exact C.d_d k x
abbrev H (C:Cpx R) (n : ℕ):Type :=
 C.Z n ⧸ (C.B n).comap (C.Z n).subtype
instance (C:Cpx R) (n : ℕ):AddCommGroup (C.H n) :=
 Submodule.Quotient.addCommGroup _
instance (C:Cpx R) (n : ℕ):Module R (C.H n) :=
 Submodule.Quotient.module _
def mkH (C:Cpx R) (n : ℕ) (x:C.obj n) (hx:x ∈ C.Z n):C.H n :=
 Submodule.Quotient.mk ⟨x,hx⟩
lemma mkH_eq_zero_iff (C:Cpx R) (n : ℕ) (x:C.obj n) (hx:x ∈ C.Z n) :
   C.mkH n x hx=0 ↔ x ∈ C.B n:=by
 exact Submodule.Quotient.mk_eq_zero _
lemma mkH_add (C:Cpx R) (n : ℕ) (x y:C.obj n) (hx:x ∈ C.Z n) (hy:y ∈ C.Z n) :
   C.mkH n (x+y) ((C.Z n).add_mem hx hy)=C.mkH n x hx+C.mkH n y hy:=rfl
lemma mkH_sub (C:Cpx R) (n : ℕ) (x y:C.obj n) (hx:x ∈ C.Z n) (hy:y ∈ C.Z n) :
   C.mkH n (x - y) ((C.Z n).sub_mem hx hy)=C.mkH n x hx - C.mkH n y hy:=rfl
lemma mkH_smul (C:Cpx R) (n : ℕ) (r:R) (x:C.obj n) (hx:x ∈ C.Z n) :
   C.mkH n (r • x) ((C.Z n).smul_mem r hx)=r • C.mkH n x hx:=rfl
lemma _co (C:Cpx R) (n : ℕ) :
   C.mkH n 0 (C.Z n).zero_mem=0:=rfl
lemma mkH_eq_mkH_iff (C:Cpx R) (n : ℕ) (x y:C.obj n) (hx:x ∈ C.Z n) (hy:y ∈ C.Z n) :
   C.mkH n x hx=C.mkH n y hy ↔ x - y ∈ C.B n:=by
 rw [← sub_eq_zero,← mkH_sub,mkH_eq_zero_iff]
lemma H_ind {C : Cpx R} {n : ℕ} {P : C.H n → Prop} (c : C.H n)
   (h:∀ x hx,P (C.mkH n x hx)):P c :=
 Quotient.inductionOn' c fun ⟨x,hx⟩=>h x hx
structure Hom (C D:Cpx R) where
 f:∀ n,C.obj n →ₗ[R] D.obj n
 comm:∀ n (x:C.obj (n+1)),f n (C.d n x)=D.d n (f (n+1) x)
lemma Hom.ext {C D : Cpx R} {g h : Hom C D} (hf : g.f = h.f) : g = h := by cases g; cases h; simp_all
namespace Hom
def id (C:Cpx R):Hom C C where
 f _:=LinearMap.id
 comm _ _:=rfl
def comp {C D E : Cpx R} (g : Hom D E) (f : Hom C D) : Hom C E where
 f n:=(g.f n).comp (f.f n)
 comm n x:=by simp [f.comm,g.comm]
def zero (C D:Cpx R):Hom C D where
 f _:=0
 comm _ _:=by simp
lemma map_Z {C D : Cpx R} (φ : Hom C D) : ∀ n {x}, x ∈ C.Z n → φ.f n x ∈ D.Z n
 | 0,_,_=>trivial
 | k+1,x,hx=>by
   change D.d k (φ.f (k+1) x)=0
   rw [← φ.comm k x,hx,map_zero]
lemma map_B {C D : Cpx R} (φ : Hom C D) (n : ℕ) {x} (hx : x ∈ C.B n) : φ.f n x ∈ D.B n := by
 rcases hx with ⟨y,rfl⟩
 exact ⟨φ.f (n+1) y,(φ.comm n y).symm⟩
def mapH {C D : Cpx R} (φ : Hom C D) (n : ℕ) : C.H n →ₗ[R] D.H n :=
 Submodule.mapQ _ _
   ((φ.f n).restrict fun _ hx => φ.map_Z n hx)
   (by rintro ⟨x,hx⟩ hx';exact φ.map_B n hx')
@[simp]
lemma mapH_mkH {C D : Cpx R} (φ : Hom C D) (n : ℕ) (x : C.obj n) (hx : x ∈ C.Z n) :
   φ.mapH n (C.mkH n x hx)=D.mkH n (φ.f n x) (φ.map_Z n hx):=rfl
@[simp]
lemma mapH_id (C:Cpx R) (n : ℕ):(id C).mapH n=LinearMap.id:=by
 apply LinearMap.ext;intro c;induction c using H_ind;rfl
lemma mapH_comp {C D E : Cpx R} (g : Hom D E) (f : Hom C D) (n : ℕ) :
   (comp g f).mapH n=(g.mapH n).comp (f.mapH n):=by
 apply LinearMap.ext;intro c;induction c using H_ind;rfl
end Hom
def QuasiIso {C D : Cpx R} (φ : Hom C D) : Prop :=
 ∀ n,Function.Bijective (φ.mapH n)
structure Homotopy {C D : Cpx R} (f g : Hom C D) where
 s:∀ n,C.obj n →ₗ[R] D.obj (n+1)
 zero:∀ x:C.obj 0,D.d 0 (s 0 x)=f.f 0 x - g.f 0 x
 succ:∀ (n : ℕ) (x:C.obj (n+1)),
   D.d (n+1) (s (n+1) x)+s n (C.d n x)=f.f (n+1) x - g.f (n+1) x
lemma Homotopy.mapH_eq {C D : Cpx R} {f g : Hom C D} (ht : Homotopy f g) (n : ℕ) :
   f.mapH n=g.mapH n:=by
 apply LinearMap.ext;intro c
 induction c using H_ind with
 | h x hx =>
   rw [Hom.mapH_mkH,Hom.mapH_mkH,mkH_eq_mkH_iff]
   cases n with
   | zero=>exact ⟨ht.s 0 x,ht.zero x⟩
   | succ k =>
     refine ⟨ht.s (k+1) x,?_⟩
     have h:=ht.succ k x
     rw [hx,map_zero,add_zero] at h
     exact h
structure HomotopyEquiv (C D:Cpx R) where
 toFun:Hom C D
 invFun:Hom D C
 left_inv:Homotopy (invFun.comp toFun) (Hom.id C)
 right_inv:Homotopy (toFun.comp invFun) (Hom.id D)
lemma HomotopyEquiv.quasiIso {C D : Cpx R} (e : HomotopyEquiv C D) : QuasiIso e.toFun := by
 intro n
 refine ⟨Function.HasLeftInverse.injective ⟨e.invFun.mapH n,fun c => ?_⟩,
   Function.HasRightInverse.surjective ⟨e.invFun.mapH n,fun c => ?_⟩⟩
 · have h:=_lCF (e.left_inv.mapH_eq n) c
   rwa [Hom.mapH_comp,Hom.mapH_id] at h
 · have h:=_lCF (e.right_inv.mapH_eq n) c
   rwa [Hom.mapH_comp,Hom.mapH_id] at h
structure SES (A B C:Cpx R) where
 i:Hom A B
 p:Hom B C
 i_inj:∀ n,Function.Injective (i.f n)
 p_surj:∀ n,Function.Surjective (p.f n)
 exact:∀ n,LinearMap.range (i.f n)=LinearMap.ker (p.f n)
namespace SES
variable {A B C : Cpx R} (S : SES A B C)
lemma p_comp_i (n : ℕ) (a:A.obj n):S.p.f n (S.i.f n a)=0:=by
 have:S.i.f n a ∈ LinearMap.range (S.i.f n):=⟨a,rfl⟩
 rw [S.exact n] at this
 exact this
lemma exists_lift_d (n : ℕ) (b:B.obj (n+1)) (hb:S.p.f (n+1) b ∈ C.Z (n+1)) :
   ∃ a:A.obj n,S.i.f n a=B.d n b:=by
 have hmem:B.d n b ∈ LinearMap.ker (S.p.f n):=by
   change S.p.f n (B.d n b)=0
   rw [S.p.comm n b]
   exact hb
 rw [← S.exact n] at hmem
 exact hmem
lemma lift_mem_Z (n : ℕ) (b:B.obj (n+1)) (a:A.obj n) (ha:S.i.f n a=B.d n b) :
   a ∈ A.Z n:=by
 cases n with
 | zero=>trivial
 | succ k =>
   change A.d k a=0
   apply S.i_inj k
   rw [S.i.comm k a,ha,B.d_d k b,map_zero]
private noncomputable def deltaRawFun (n : ℕ) (z:C.Z (n+1)):A.H n :=
 let b:=(S.p_surj (n+1) z.1).choose
 let hb:S.p.f (n+1) b ∈ C.Z (n+1):=by
   rw [(S.p_surj (n+1) z.1).choose_spec];exact z.2
 let a:=(S.exists_lift_d n b hb).choose
 A.mkH n a (S.lift_mem_Z n b a (S.exists_lift_d n b hb).choose_spec)
private lemma deltaRawFun_eq (n : ℕ) (z:C.obj (n+1)) (hz:z ∈ C.Z (n+1))
   (b:B.obj (n+1)) (hb:S.p.f (n+1) b=z)
   (a:A.obj n) (ha:S.i.f n a=B.d n b) :
   S.deltaRawFun n ⟨z,hz⟩=A.mkH n a (S.lift_mem_Z n b a ha):=by
 dsimp only [deltaRawFun]
 have hb':S.p.f (n+1) (S.p_surj (n+1) z).choose=z :=
   (S.p_surj (n+1) z).choose_spec
 have hbZ':S.p.f (n+1) (S.p_surj (n+1) z).choose ∈ C.Z (n+1):=by
   rw [hb'];exact hz
 have ha':S.i.f n (S.exists_lift_d n (S.p_surj (n+1) z).choose hbZ').choose =
     B.d n (S.p_surj (n+1) z).choose :=
   (S.exists_lift_d n (S.p_surj (n+1) z).choose hbZ').choose_spec
 rw [mkH_eq_mkH_iff]
 have hdiff:(S.p_surj (n+1) z).choose - b ∈ LinearMap.ker (S.p.f (n+1)):=by
   change S.p.f (n+1) ((S.p_surj (n+1) z).choose - b)=0
   rw [map_sub,hb',hb,sub_self]
 rw [← S.exact (n+1)] at hdiff
 rcases hdiff with ⟨u,hu⟩
 refine ⟨u,S.i_inj n ?_⟩
 rw [S.i.comm n u,hu,map_sub,map_sub,ha',ha]
noncomputable def delta (n : ℕ):C.H (n+1) →ₗ[R] A.H n :=
 let raw:C.Z (n+1) →ₗ[R] A.H n :=
   { toFun := S.deltaRawFun n
     map_add':=fun z₁ z₂ => by
       rcases S.p_surj (n+1) z₁.1 with ⟨b₁,h1⟩
       rcases S.p_surj (n+1) z₂.1 with ⟨b₂,h2⟩
       rcases S.exists_lift_d n b₁ (by rw [h1];exact z₁.2) with ⟨a₁,ha₁⟩
       rcases S.exists_lift_d n b₂ (by rw [h2];exact z₂.2) with ⟨a₂,ha₂⟩
       change S.deltaRawFun n ⟨z₁.1+z₂.1,_⟩=_
       rw [S.deltaRawFun_eq n z₁.1 z₁.2 b₁ h1 a₁ ha₁,
           S.deltaRawFun_eq n z₂.1 z₂.2 b₂ h2 a₂ ha₂,
           S.deltaRawFun_eq n (z₁.1+z₂.1) ((C.Z (n+1)).add_mem z₁.2 z₂.2)
             (b₁ + b₂) (by rw [map_add,h1,h2]) (a₁ + a₂) (by rw [map_add,map_add,ha₁,ha₂]),
           mkH_add]
     map_smul':=fun r z=>by
       rcases S.p_surj (n+1) z.1 with ⟨b,h⟩
       rcases S.exists_lift_d n b (by rw [h];exact z.2) with ⟨a,ha⟩
       change S.deltaRawFun n ⟨r • z.1,_⟩=r • S.deltaRawFun n z
       rw [S.deltaRawFun_eq n z.1 z.2 b h a ha,
           S.deltaRawFun_eq n (r • z.1) ((C.Z (n+1)).smul_mem r z.2)
             (r • b) (by rw [map_smul,h]) (r • a) (by rw [map_smul,map_smul,ha]),
           mkH_smul] }
 Submodule.liftQ _ raw (by
   rintro ⟨z,hz⟩ hz'
   rcases hz' with ⟨y,rfl⟩
   change S.deltaRawFun n ⟨C.d (n+1) y,hz⟩=0
   rcases S.p_surj (n+2) y with ⟨w,hw⟩
   rw [S.deltaRawFun_eq n (C.d (n+1) y) hz (B.d (n+1) w)
     (by rw [S.p.comm (n+1) w,hw]) 0 (by rw [map_zero,B.d_d n w])]
   rfl)
lemma delta_mkH (n : ℕ) (z:C.obj (n+1)) (hz:z ∈ C.Z (n+1))
   (b:B.obj (n+1)) (hb:S.p.f (n+1) b=z)
   (a:A.obj n) (ha:S.i.f n a=B.d n b) :
   S.delta n (C.mkH (n+1) z hz)=A.mkH n a (S.lift_mem_Z n b a ha) :=
 S.deltaRawFun_eq n z hz b hb a ha
lemma exact_B (n : ℕ):LinearMap.range (S.i.mapH n)=LinearMap.ker (S.p.mapH n):=by
 ext c
 induction c using H_ind with
 | h b hb =>
   constructor
   · rintro ⟨a,ha⟩
     induction a using H_ind with
     | h x hx =>
       rw [LinearMap.mem_ker,← ha,Hom.mapH_mkH,Hom.mapH_mkH,mkH_eq_zero_iff,S.p_comp_i]
       exact (C.B n).zero_mem
   · intro hc
     rw [LinearMap.mem_ker,Hom.mapH_mkH,mkH_eq_zero_iff] at hc
     rcases hc with ⟨y,hy⟩
     rcases S.p_surj (n+1) y with ⟨w,hw⟩
     have hdiff:b - B.d n w ∈ LinearMap.ker (S.p.f n):=by
       change S.p.f n (b - B.d n w)=0
       rw [map_sub,S.p.comm n w,hw,hy,sub_self]
     rw [← S.exact n] at hdiff
     rcases hdiff with ⟨a,ha⟩
     have haZ:a ∈ A.Z n:=by
       cases n with
       | zero=>trivial
       | succ k =>
         change A.d k a=0
         apply S.i_inj k
         rw [S.i.comm k a,ha,map_sub,hb,B.d_d k w,sub_self,map_zero]
     refine ⟨A.mkH n a haZ,?_⟩
     rw [Hom.mapH_mkH,mkH_eq_mkH_iff,ha]
     exact ⟨-w,by simp [map_neg]⟩
lemma exact_C (n : ℕ):LinearMap.range (S.p.mapH (n+1))=LinearMap.ker (S.delta n):=by
 ext c
 induction c using H_ind with
 | h z hz =>
   constructor
   · rintro ⟨b,hb⟩
     induction b using H_ind with
     | h x hx =>
       rw [LinearMap.mem_ker,← hb,Hom.mapH_mkH,S.delta_mkH n _ _ x rfl 0 (by rw [map_zero,hx])]
       rfl
   · intro hc
     rw [LinearMap.mem_ker] at hc
     rcases S.p_surj (n+1) z with ⟨b,hb⟩
     rcases S.exists_lift_d n b (by rw [hb];exact hz) with ⟨a,ha⟩
     rw [S.delta_mkH n z hz b hb a ha,mkH_eq_zero_iff] at hc
     rcases hc with ⟨u,hu⟩
     have hbZ:b - S.i.f (n+1) u ∈ B.Z (n+1):=by
       change B.d n (b - S.i.f (n+1) u)=0
       rw [map_sub,← S.i.comm n u,hu,ha,sub_self]
     refine ⟨B.mkH (n+1) (b - S.i.f (n+1) u) hbZ,?_⟩
     rw [Hom.mapH_mkH,mkH_eq_mkH_iff]
     convert (C.B (n+1)).zero_mem using 1
     rw [map_sub,hb,S.p_comp_i,sub_zero,sub_self]
lemma exact_A (n : ℕ):LinearMap.range (S.delta n)=LinearMap.ker (S.i.mapH n):=by
 ext c
 induction c using H_ind with
 | h a ha =>
   constructor
   · rintro ⟨z,hz⟩
     induction z using H_ind with
     | h w hw =>
       rcases S.p_surj (n+1) w with ⟨b,hb⟩
       rcases S.exists_lift_d n b (by rw [hb];exact hw) with ⟨a',ha'⟩
       rw [S.delta_mkH n w hw b hb a' ha'] at hz
       rw [LinearMap.mem_ker,← hz,Hom.mapH_mkH,mkH_eq_zero_iff]
       exact ⟨b,ha'.symm⟩
   · intro hc
     rw [LinearMap.mem_ker,Hom.mapH_mkH,mkH_eq_zero_iff] at hc
     rcases hc with ⟨b,hb⟩
     have hz:S.p.f (n+1) b ∈ C.Z (n+1):=by
       change C.d n (S.p.f (n+1) b)=0
       rw [← S.p.comm n b,hb,S.p_comp_i]
     exact ⟨C.mkH (n+1) (S.p.f (n+1) b) hz,S.delta_mkH n _ hz b rfl a hb.symm⟩
lemma p_mapH_zero_surj:Function.Surjective (S.p.mapH 0):=by
 intro c
 induction c using H_ind with
 | h z _ =>
   rcases S.p_surj 0 z with ⟨b,hb⟩
   have hbZ:b ∈ B.Z 0:=trivial
   exact ⟨B.mkH 0 b hbZ,by rw [Hom.mapH_mkH];congr 1⟩
lemma delta_nat {A' B' C' : Cpx R} (S' : SES A' B' C')
   (fA:Hom A A') (fB:Hom B B') (fC:Hom C C')
   (hi:∀ n x,fB.f n (S.i.f n x)=S'.i.f n (fA.f n x))
   (hp:∀ n x,fC.f n (S.p.f n x)=S'.p.f n (fB.f n x))
   (n : ℕ) :
   (fA.mapH n).comp (S.delta n)=(S'.delta n).comp (fC.mapH (n+1)):=by
 apply LinearMap.ext;intro c
 induction c using H_ind with
 | h z hz =>
   rcases S.p_surj (n+1) z with ⟨b,hb⟩
   rcases S.exists_lift_d n b (by rw [hb];exact hz) with ⟨a,ha⟩
   simp only [LinearMap.comp_apply]
   rw [S.delta_mkH n z hz b hb a ha,Hom.mapH_mkH,Hom.mapH_mkH]
   symm
   exact S'.delta_mkH n (fC.f (n+1) z) (fC.map_Z (n+1) hz)
     (fB.f (n+1) b) (by rw [← hp (n+1) b,hb])
     (fA.f n a) (by rw [← hi n a,ha,fB.comm n b])
end SES
structure SubCpx (C:Cpx R) where
 sub:∀ n,Submodule R (C.obj n)
 d_mem : ∀ n {x}, x ∈ sub (n + 1) → C.d n x ∈ sub n
namespace SubCpx
variable {C : Cpx R} (S : SubCpx C)
def toCpx:Cpx R where
 obj n:=S.sub n
 d n:=(C.d n).restrict fun _ hx=>S.d_mem n hx
 dd n:=by ext x;exact C.d_d n x.1
def incl:Hom S.toCpx C where
 f n:=(S.sub n).subtype
 comm _ _:=rfl
def quotCpx:Cpx R where
 obj n:=C.obj n ⧸ S.sub n
 d n:=Submodule.mapQ (S.sub (n+1)) (S.sub n) (C.d n) (fun _ hx=>S.d_mem n hx)
 dd n:=by
   apply LinearMap.ext;intro x
   refine Quotient.inductionOn' x fun y => ?_
   change Submodule.Quotient.mk (C.d n (C.d (n+1) y))=0
   rw [C.d_d n y];rfl
def proj:Hom C S.quotCpx where
 f n:=(S.sub n).mkQ
 comm _ _:=rfl
def ses:SES S.toCpx C S.quotCpx where
 i:=S.incl
 p:=S.proj
 i_inj _:=Subtype.val_injective
 p_surj n:=Submodule.mkQ_surjective (S.sub n)
 exact n:=by
   ext x
   change (∃ y:S.sub n,y.1=x) ↔ (S.sub n).mkQ x=0
   rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
   exact ⟨fun ⟨y,hy⟩=>hy ▸ y.2,fun hx=>⟨⟨x,hx⟩,rfl⟩⟩
end SubCpx
section FieldLemmas
variable {k : Type} [Field k]
lemma finite_of_exact {V W U : Type} [AddCommGroup V] [Module k V]
   [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]
   (f:V →ₗ[k] W) (g:W →ₗ[k] U) (hex:LinearMap.range f=LinearMap.ker g)
   [Module.Finite k V] [Module.Finite k U]:Module.Finite k W:=by
 have h1:Module.Finite k (LinearMap.ker g):=by
   rw [← hex];exact Module.Finite.range f
 have h2:Module.Finite k (W ⧸ LinearMap.ker g) :=
   Module.Finite.equiv (LinearMap.quotKerEquivRange g).symm
 exact Module.Finite.of_submodule_quotient (LinearMap.ker g)
lemma subsingleton_of_exact {V W U : Type} [AddCommGroup V] [Module k V]
   [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]
   (f:V →ₗ[k] W) (g:W →ₗ[k] U) (hex:LinearMap.range f=LinearMap.ker g)
   [Subsingleton V] [Subsingleton U]:Subsingleton W:=by
 refine subsingleton_iff.mpr fun x y => ?_
 have hxy:x - y ∈ LinearMap.ker g:=Subsingleton.elim _ _
 rw [← hex] at hxy
 rcases hxy with ⟨v,hv⟩
 rw [Subsingleton.elim v 0,map_zero] at hv
 exact sub_eq_zero.mp hv.symm
lemma _H {V W U : Type} [AddCommGroup V] [Module k V]
   [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]
   (f:V →ₗ[k] W) (g:W →ₗ[k] U) (hex:LinearMap.range f=LinearMap.ker g)
   [Module.Finite k W] :
   (Module.finrank k W : ℤ) =
     (Module.finrank k (LinearMap.range f) : ℤ)+(Module.finrank k (LinearMap.range g) : ℤ):=by
 have h:=LinearMap.finrank_range_add_finrank_ker g
 rw [← hex] at h
 omega
lemma SES.euler_add {A B C : Cpx k} (S : SES A B C) (N : ℕ)
   (hAf:∀ i,Module.Finite k (A.H i))
   (hCf:∀ i,Module.Finite k (C.H i))
   (_hA0:∀ i,N < i → Subsingleton (A.H i))
   (hC0:∀ i,N < i → Subsingleton (C.H i)) :
   (∑ i ∈ Finset.range (N+1),(-1 : ℤ) ^ i * (Module.finrank k (B.H i) : ℤ)) =
   (∑ i ∈ Finset.range (N+1),(-1 : ℤ) ^ i * (Module.finrank k (A.H i) : ℤ)) +
   (∑ i ∈ Finset.range (N+1),(-1 : ℤ) ^ i * (Module.finrank k (C.H i) : ℤ)):=by
 have hBf:∀ i,Module.Finite k (B.H i):=fun i =>
   have:=hAf i;have:=hCf i
   finite_of_exact (S.i.mapH i) (S.p.mapH i) (S.exact_B i)
 have hdim_A:∀ i,(Module.finrank k (A.H i) : ℤ) =
     (Module.finrank k (LinearMap.range (S.delta i)) : ℤ) +
     (Module.finrank k (LinearMap.range (S.i.mapH i)) : ℤ):=fun i=>by
   have:=hAf i
   exact _H (S.delta i) (S.i.mapH i) (S.exact_A i)
 have hdim_B:∀ i,(Module.finrank k (B.H i) : ℤ) =
     (Module.finrank k (LinearMap.range (S.i.mapH i)) : ℤ) +
     (Module.finrank k (LinearMap.range (S.p.mapH i)) : ℤ):=fun i=>by
   have:=hBf i
   exact _H (S.i.mapH i) (S.p.mapH i) (S.exact_B i)
 have hdim_C_zero:(Module.finrank k (C.H 0) : ℤ) =
     (Module.finrank k (LinearMap.range (S.p.mapH 0)) : ℤ):=by
   rw [LinearMap.range_eq_top.mpr S.p_mapH_zero_surj,finrank_top]
 have hdim_C_succ:∀ i,(Module.finrank k (C.H (i+1)) : ℤ) =
     (Module.finrank k (LinearMap.range (S.p.mapH (i+1))) : ℤ) +
     (Module.finrank k (LinearMap.range (S.delta i)) : ℤ):=fun i=>by
   have:=hCf (i+1)
   exact _H (S.p.mapH (i+1)) (S.delta i) (S.exact_C i)
 have hδN:Module.finrank k (LinearMap.range (S.delta N))=0:=by
   have:=hC0 (N+1) (by omega)
   have:Subsingleton (LinearMap.range (S.delta N)) :=
     subsingleton_iff.mpr fun a b=>by
       apply Subtype.ext
       rcases a.2 with ⟨y,hy⟩;rcases b.2 with ⟨y',hy'⟩
       rw [← hy,← hy',Subsingleton.elim y y']
   exact Module.finrank_zero_of_subsingleton
 have htel:∀ m,(∑ i ∈ Finset.range (m+1),
     (-1 : ℤ) ^ i * ((Module.finrank k (A.H i) : ℤ) - (Module.finrank k (B.H i) : ℤ) +
       (Module.finrank k (C.H i) : ℤ))) =
     (-1 : ℤ) ^ m * (Module.finrank k (LinearMap.range (S.delta m)) : ℤ):=by
   intro m
   induction m with
   | zero =>
     simp only [Nat.zero_add,Finset.range_one,Finset.sum_singleton,pow_zero,one_mul]
     linarith [hdim_A 0,hdim_B 0,hdim_C_zero]
   | succ m ih =>
     rw [Finset.sum_range_succ,ih]
     have hpow:(-1 : ℤ) ^ (m+1) = -((-1 : ℤ) ^ m):=by ring
     rw [hpow,hdim_A (m+1),hdim_B (m+1),hdim_C_succ m]
     ring
 have hN:=htel N
 rw [hδN,Nat.cast_zero,mul_zero] at hN
 have hsplit:(∑ i ∈ Finset.range (N+1),
     (-1 : ℤ) ^ i * ((Module.finrank k (A.H i) : ℤ) - (Module.finrank k (B.H i) : ℤ) +
       (Module.finrank k (C.H i) : ℤ))) =
     (∑ i ∈ Finset.range (N+1),(-1 : ℤ) ^ i * (Module.finrank k (A.H i) : ℤ)) -
     (∑ i ∈ Finset.range (N+1),(-1 : ℤ) ^ i * (Module.finrank k (B.H i) : ℤ)) +
     (∑ i ∈ Finset.range (N+1),(-1 : ℤ) ^ i * (Module.finrank k (C.H i) : ℤ)):=by
   simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
 linarith
lemma five_lemma
   {A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 : Type}
   [AddCommGroup A1] [Module k A1] [AddCommGroup A2] [Module k A2]
   [AddCommGroup A3] [Module k A3] [AddCommGroup A4] [Module k A4]
   [AddCommGroup A5] [Module k A5]
   [AddCommGroup B1] [Module k B1] [AddCommGroup B2] [Module k B2]
   [AddCommGroup B3] [Module k B3] [AddCommGroup B4] [Module k B4]
   [AddCommGroup B5] [Module k B5]
   (a1:A1 →ₗ[k] A2) (a2:A2 →ₗ[k] A3) (a3:A3 →ₗ[k] A4) (a4:A4 →ₗ[k] A5)
   (b1:B1 →ₗ[k] B2) (b2:B2 →ₗ[k] B3) (b3:B3 →ₗ[k] B4) (b4:B4 →ₗ[k] B5)
   (f1:A1 →ₗ[k] B1) (f2:A2 →ₗ[k] B2) (f3:A3 →ₗ[k] B3)
   (f4:A4 →ₗ[k] B4) (f5:A5 →ₗ[k] B5)
   (ha2:LinearMap.range a1=LinearMap.ker a2)
   (ha3:LinearMap.range a2=LinearMap.ker a3)
   (ha4:LinearMap.range a3=LinearMap.ker a4)
   (hb2:LinearMap.range b1=LinearMap.ker b2)
   (hb3:LinearMap.range b2=LinearMap.ker b3)
   (hb4:LinearMap.range b3=LinearMap.ker b4)
   (hsq1:∀ x,f2 (a1 x)=b1 (f1 x))
   (hsq2:∀ x,f3 (a2 x)=b2 (f2 x))
   (hsq3:∀ x,f4 (a3 x)=b3 (f3 x))
   (hsq4:∀ x,f5 (a4 x)=b4 (f4 x))
   (hf1:Function.Surjective f1)
   (hf2:Function.Bijective f2)
   (hf4:Function.Bijective f4)
   (hf5:Function.Injective f5) :
   Function.Bijective f3:=by
 constructor
 · rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
   intro x hx
   have h4:f4 (a3 x)=0:=by rw [hsq3,hx,map_zero]
   have ha3x:a3 x=0:=hf4.1 (by simpa using h4)
   have hx':x ∈ LinearMap.range a2:=by rw [ha3];exact ha3x
   rcases hx' with ⟨y,rfl⟩
   have h2:f2 y ∈ LinearMap.ker b2:=by
     change b2 (f2 y)=0;rw [← hsq2];exact hx
   rw [← hb2] at h2
   rcases h2 with ⟨z,hz⟩
   rcases hf1 z with ⟨w,rfl⟩
   have hw:a1 w=y:=hf2.1 (by rw [hsq1];exact hz)
   rw [← hw]
   have:a1 w ∈ LinearMap.ker a2:=by rw [← ha2];exact ⟨w,rfl⟩
   exact this
 · intro y
   have hy4:b3 y ∈ LinearMap.ker b4:=by
     change b4 (b3 y)=0;have:b3 y ∈ LinearMap.range b3:=⟨y,rfl⟩;rw [hb4] at this;exact this
   rcases hf4.2 (b3 y) with ⟨x4,hx4⟩
   have hx4_ker:a4 x4 ∈ LinearMap.ker f5:=by
     change f5 (a4 x4)=0;rw [hsq4,hx4];exact hy4
   have:a4 x4=0:=hf5 (by simpa using hx4_ker)
   have hx4_range:x4 ∈ LinearMap.range a3:=by rw [ha4];exact this
   rcases hx4_range with ⟨x3,rfl⟩
   have hdiff:y - f3 x3 ∈ LinearMap.ker b3:=by
     change b3 (y - f3 x3)=0;rw [map_sub,← hsq3,hx4,sub_self]
   rw [← hb3] at hdiff
   rcases hdiff with ⟨z2,hz2⟩
   rcases hf2.2 z2 with ⟨x2,rfl⟩
   refine ⟨x3+a2 x2,?_⟩
   rw [map_add,hsq2,hz2,add_sub_cancel]
end FieldLemmas
end Cpx
abbrev _cW (p : ℕ):=stdSimplex ℝ (Fin (p+1))
abbrev Sing (p : ℕ) (X:Type) [TopologicalSpace X]:=C(_cW p,X)
noncomputable def _cA {p q : ℕ} (f : Fin (p + 1) → Fin (q + 1)) : C(_cW p, _cW q) :=
 ⟨stdSimplex.map f,stdSimplex.continuous_map f⟩
@[simp]
lemma _bC {p q r : ℕ} (g : Fin (q + 1) → Fin (r + 1)) (f : Fin (p + 1) → Fin (q + 1)) :
   (_cA g).comp (_cA f)=_cA (g ∘ f):=by
 ext s j;exact congr_fun (congr_arg DFunLike.coe (stdSimplex.map_comp_apply f g s)) j
@[simp]
lemma _bW (p : ℕ):_cA (id:Fin (p+1) → Fin (p+1))=ContinuousMap.id _:=by
 ext s j;exact congr_fun (congr_arg DFunLike.coe (stdSimplex.map_id_apply s)) j
noncomputable def _cn (p : ℕ) (i:Fin (p+2)):C(_cW p,_cW (p+1)) :=
 _cA i.succAbove
lemma _bj (p : ℕ) (i:Fin (p+2)) (j:Fin (p+2)) (h:i ≤ j) :
   (_cn (p+1) j.succ).comp (_cn p i) =
   (_cn (p+1) i.castSucc).comp (_cn p j):=by
 dsimp [_cn]
 rw [_bC,_bC]
 congr 1
 funext k
 rw [Function.comp_apply,Function.comp_apply]
 simp only [Fin.succAbove]
 split_ifs with ha hb hc hd he hf hg hh
 all_goals first | rfl | (exfalso;simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ,Fin.le_def] at *;omega)
def Sing.map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
   {p : ℕ} (σ : Sing p X) : Sing p Y := f.comp σ
noncomputable def Sing.face {X : Type} [TopologicalSpace X] {p : ℕ}
   (σ : Sing (p+1) X) (i:Fin (p+2)):Sing p X :=
 σ.comp (_cn p i)
noncomputable def _cU (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] (p : ℕ) :
   (Sing (p+1) X →₀ R) →ₗ[R] (Sing p X →₀ R) :=
 Finsupp.linearCombination R fun σ : Sing (p+1) X =>
   ∑ i:Fin (p+2),(-1:R) ^ i.val • Finsupp.single (σ.face i) 1
lemma _bF (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] (p : ℕ)
   (σ : Sing (p+1) X) :
   _cU R X p (Finsupp.single σ 1) =
   ∑ i:Fin (p+2),(-1:R) ^ i.val • Finsupp.single (σ.face i) 1:=by
 simp [_cU]
lemma _aN (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] (p : ℕ) :
   (_cU R X p).comp (_cU R X (p+1))=0:=by
 apply Finsupp.lhom_ext';intro σ;apply LinearMap.ext;intro r
 simp only [LinearMap.comp_apply,Finsupp.lsingle_apply,LinearMap.zero_apply]
 have hsm:Finsupp.single σ r=r • Finsupp.single σ (1:R):=by
   rw [Finsupp.smul_single,smul_eq_mul,mul_one]
 rw [hsm,map_smul,map_smul]
 suffices h0:_cU R X p (_cU R X (p+1) (Finsupp.single σ 1))=0 by rw [h0,smul_zero]
 rw [_bF,map_sum]
 simp_rw [map_smul,_bF,Finset.smul_sum,smul_smul,← pow_add]
 let S:=Finset.univ.filter fun x:Fin (p+3) × Fin (p+2)=>x.2.castSucc < x.1
 let T:=Finset.univ.filter fun x:Fin (p+3) × Fin (p+2)=>x.1 ≤ x.2.castSucc
 have hpart:(∑ j:Fin (p+3),∑ i:Fin (p+2),
     (-1:R) ^ (j.val+i.val) • Finsupp.single ((σ.face j).face i) (1:R)) =
     (∑ x ∈ S,(-1:R) ^ (x.1.val+x.2.val) • Finsupp.single ((σ.face x.1).face x.2) (1:R)) +
     (∑ x ∈ T,(-1:R) ^ (x.1.val+x.2.val) • Finsupp.single ((σ.face x.1).face x.2) (1:R)):=by
   rw [← Fintype.sum_prod_type',← Finset.sum_union]
   · congr 1;ext ⟨j,i⟩;simp only [S,T,Finset.mem_union,Finset.mem_filter,
       Finset.mem_univ,true_and];exact iff_of_true trivial (lt_or_ge i.castSucc j)
   · rw [Finset.disjoint_left];intro ⟨j,i⟩ hS hT
     simp only [S,T,Finset.mem_filter,Finset.mem_univ,true_and] at hS hT
     exact not_le_of_gt hS hT
 rw [hpart]
 have hbij:∑ x ∈ S,(-1:R) ^ (x.1.val+x.2.val) • Finsupp.single ((σ.face x.1).face x.2) (1:R) =
     -∑ x ∈ T,(-1:R) ^ (x.1.val+x.2.val) • Finsupp.single ((σ.face x.1).face x.2) (1:R):=by
   rw [← Finset.sum_neg_distrib]
   refine Finset.sum_bij (fun x hx=>(x.2.castSucc,x.1.pred (by
     simp only [S,Finset.mem_filter,Finset.mem_univ,true_and] at hx
     intro h;rw [h] at hx;exact Fin.not_lt_zero _ hx))) ?_ ?_ ?_ ?_
   · intro ⟨j,i⟩ hx
     simp only [S,T,Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
     have hlt:i.val < j.val:=hx
     change i.val ≤ j.val - 1;omega
   · intro ⟨j1,i1⟩ h1 ⟨j2,i2⟩ h2 heq
     simp only [Prod.mk.injEq] at heq
     exact Prod.ext (by simpa using congrArg Fin.succ heq.2) (Fin.castSucc_injective _ heq.1)
   · intro ⟨j,i⟩ hy
     simp only [T,Finset.mem_filter,Finset.mem_univ,true_and] at hy
     have hne:j ≠ Fin.last (p+2):=by
       intro h;have hj:j.val=p+2:=congrArg Fin.val h
       have hi:i.val < p+2:=i.isLt
       have:j.val ≤ i.val:=hy;omega
     refine ⟨(i.succ,j.castPred hne),?_,by ext <;> simp⟩
     simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
     simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ,Fin.coe_castPred]
     exact Nat.lt_succ_of_le hy
   · intro ⟨j,i⟩ hx
     simp only [S,Finset.mem_filter,Finset.mem_univ,true_and] at hx
     set j':Fin (p+2):=j.pred (by intro h;rw [h] at hx;exact Fin.not_lt_zero _ hx)
     have hjj:j=j'.succ:=(Fin.succ_pred j _).symm
     have hlt:i.val < j.val:=hx
     have hle:i ≤ j':=by
       change i.val ≤ j.val - 1;omega
     have hface:(σ.face j).face i=(σ.face i.castSucc).face j':=by
       dsimp [Sing.face]
       rw [hjj]
       change σ.comp ((_cn (p+1) j'.succ).comp (_cn p i)) =
              σ.comp ((_cn (p+1) i.castSucc).comp (_cn p j'))
       rw [_bj p i j' hle]
     have hsign:(-1:R) ^ (j.val+i.val) = -((-1:R) ^ (i.castSucc.val+j'.val)):=by
       have hjv:j.val=j'.val+1:=by rw [hjj];rfl
       rw [hjv,Fin.val_castSucc,show j'.val+1+i.val=(i.val+j'.val)+1 by omega,
         pow_succ,mul_neg_one]
     rw [hface,hsign,neg_smul]
 rw [hbij,neg_add_cancel]
noncomputable abbrev SingCpx (R:Type) [CommRing R] (X:Type) [TopologicalSpace X]:Cpx R where
 obj p:=Sing p X →₀ R
 add _:=inferInstance
 mod _:=inferInstance
 d p:=_cU R X p
 dd p:=_aN R X p
noncomputable def SingCpx.map (R : Type) [CommRing R] {X Y : Type}
   [TopologicalSpace X] [TopologicalSpace Y] (f:C(X,Y)) :
   Cpx.Hom (SingCpx R X) (SingCpx R Y) where
 f p:=Finsupp.lmapDomain R R (Sing.map f)
 comm p x:=by
   have:(Finsupp.lmapDomain R R (Sing.map f)).comp (_cU R X p) =
       (_cU R Y p).comp (Finsupp.lmapDomain R R (Sing.map f)):=by
     apply Finsupp.lhom_ext';intro σ;apply LinearMap.ext;intro r
     simp only [LinearMap.comp_apply,Finsupp.lsingle_apply,Finsupp.lmapDomain_apply,
       Finsupp.mapDomain_single]
     have hsm:Finsupp.single σ r=r • Finsupp.single σ (1:R):=by
       rw [Finsupp.smul_single,smul_eq_mul,mul_one]
     have hsm':Finsupp.single (Sing.map f σ) r=r • Finsupp.single (Sing.map f σ) (1:R):=by
       rw [Finsupp.smul_single,smul_eq_mul,mul_one]
     rw [hsm,hsm',map_smul,_bF,Finsupp.mapDomain_smul,map_smul,_bF,
         Finsupp.mapDomain_finsetSum]
     congr 1
     refine Finset.sum_congr rfl fun i _ => ?_
     rw [Finsupp.mapDomain_smul,Finsupp.mapDomain_single]
     rfl
   exact _lCF this x
@[simp]
lemma SingCpx.map_id (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] :
   SingCpx.map R (ContinuousMap.id X)=Cpx.Hom.id (SingCpx R X):=by
 apply Cpx.Hom.ext;funext p;apply Finsupp.lhom_ext';intro σ;apply LinearMap.ext_ring
 simp [SingCpx.map,Sing.map,Cpx.Hom.id,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
lemma SingCpx.map_comp (R : Type) [CommRing R] {X Y Z : Type}
   [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
   (g:C(Y,Z)) (f:C(X,Y)) :
   SingCpx.map R (g.comp f)=Cpx.Hom.comp (SingCpx.map R g) (SingCpx.map R f):=by
 apply Cpx.Hom.ext;funext p;apply Finsupp.lhom_ext';intro σ;apply LinearMap.ext_ring
 simp [SingCpx.map,Sing.map,Cpx.Hom.comp,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,
   ContinuousMap.comp_assoc]
abbrev SingH (R:Type) [CommRing R] (n : ℕ) (X:Type) [TopologicalSpace X]:Type :=
 (SingCpx R X).H n
noncomputable def SingH.map (R : Type) [CommRing R] (n : ℕ) {X Y : Type}
   [TopologicalSpace X] [TopologicalSpace Y] (f:C(X,Y)) :
   SingH R n X →ₗ[R] SingH R n Y :=
 (SingCpx.map R f).mapH n
@[simp]
lemma SingH.map_id (R:Type) [CommRing R] (n : ℕ) (X:Type) [TopologicalSpace X] :
   SingH.map R n (ContinuousMap.id X)=LinearMap.id:=by
 change (SingCpx.map R (ContinuousMap.id X)).mapH n=LinearMap.id
 rw [SingCpx.map_id,Cpx.Hom.mapH_id]
lemma SingH.map_comp (R : Type) [CommRing R] (n : ℕ) {X Y Z : Type}
   [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
   (g:C(Y,Z)) (f:C(X,Y)) :
   SingH.map R n (g.comp f)=(SingH.map R n g).comp (SingH.map R n f):=by
 change (SingCpx.map R (g.comp f)).mapH n=_
 rw [SingCpx.map_comp,Cpx.Hom.mapH_comp];rfl
noncomputable def SingH.congr (R : Type) [CommRing R] (n : ℕ) {X Y : Type}
   [TopologicalSpace X] [TopologicalSpace Y] (e:X ≃ₜ Y) :
   SingH R n X ≃ₗ[R] SingH R n Y :=
 LinearEquiv.ofLinearMap (SingH.map R n ⟨e,e.continuous⟩)
   (SingH.map R n ⟨e.symm,e.symm.continuous⟩)
   (by rw [← SingH.map_comp];convert SingH.map_id R n Y;ext x;simp)
   (by rw [← SingH.map_comp];convert SingH.map_id R n X;ext x;simp)
def _ch (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A:Set X) (p : ℕ):Submodule R (Sing p X →₀ R) where
 carrier := {c | ∀ σ, c σ ≠ 0 → Set.range σ ⊆ A}
 zero_mem':=by simp
 add_mem' := fun {x y} hx hy σ hσ => by
   by_cases h1:x σ = 0
   · exact hy σ (by simpa [h1] using hσ)
   · exact hx σ h1
 smul_mem':=fun r x hx σ hσ =>
   hx σ fun h0=>hσ (by simp [h0])
@[simp]
lemma _bm (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A:Set X) (p : ℕ) (c:Sing p X →₀ R) :
   c ∈ _ch R A p ↔ ∀ σ,c σ ≠ 0 → Set.range σ ⊆ A:=Iff.rfl
noncomputable def _bI (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A:Set X):Cpx.SubCpx (SingCpx R X) where
 sub p:=_ch R A p
 d_mem p {x} hx := by
   classical
   let x':Sing (p+1) X →₀ R:=x
   intro τ hτ
   have hτs : τ ∈ (_cU R X p x').support:=Finsupp.mem_support_iff.mpr hτ
   have hxsum:x'=∑ σ ∈ x'.support,Finsupp.single σ (x' σ):=(Finsupp.sum_single x').symm
   rw [hxsum,map_sum] at hτs
   rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hτs) with ⟨σ,hσ,hτ'⟩
   have hsm:Finsupp.single σ (x' σ)=x' σ • Finsupp.single σ (1:R):=by
     rw [Finsupp.smul_single,smul_eq_mul,mul_one]
   rw [hsm,map_smul,_bF] at hτ'
   rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum (Finsupp.support_smul hτ')) with ⟨i,_,hi⟩
   have hτeq : τ = σ.face i:=by
     by_contra h
     have:=Finsupp.support_smul hi
     simp [Finsupp.mem_support_iff,h] at this
   subst hτeq
   rintro _ ⟨t,rfl⟩
   exact hx σ (_fMS hσ) ⟨_cn p i t,rfl⟩
def _bR {X : Type} [TopologicalSpace X] (A : Set X) : C(A, X) :=
 ⟨Subtype.val,continuous_subtype_val⟩
noncomputable def _bG (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A:Set X):Cpx.Hom (SingCpx R A) (_bI R A).toCpx where
 f p :=
   { toFun := fun c => ⟨Finsupp.lmapDomain R R (Sing.map (_bR A)) c, by
       classical
       intro τ hτ
       have hτs : τ ∈ (Finsupp.mapDomain (Sing.map (_bR A)) (c:Sing p A →₀ R)).support :=
         Finsupp.mem_support_iff.mpr hτ
       rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτs) with ⟨σ,_,rfl⟩
       rintro _ ⟨t,rfl⟩;exact (σ t).2⟩
     map_add':=fun x y=>Subtype.ext (map_add _ x y)
     map_smul':=fun r x=>Subtype.ext (map_smul _ r x) }
 comm p x:=Subtype.ext ((SingCpx.map R (_bR A)).comm p x)
lemma _Q (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A:Set X) (p : ℕ):Function.Bijective ((_bG R A).f p):=by
 classical
 constructor
 · intro x y h
   have hv:Finsupp.lmapDomain R R (Sing.map (_bR A) (p:=p)) x =
             Finsupp.lmapDomain R R (Sing.map (_bR A) (p:=p)) y :=
     congrArg Subtype.val h
   have hinj:Function.Injective (Sing.map (_bR A) (p:=p)):=by
     intro σ τ hst;ext t;exact congrArg (fun f:Sing p X=>f t) hst
   exact Finsupp.mapDomain_injective hinj hv
 · rintro ⟨c,hc⟩
   let c':Sing p X →₀ R:=c
   have:∃ x:Sing p A →₀ R,
       Finsupp.lmapDomain R R (Sing.map (_bR A) (p:=p)) x=c':=by
     let lift (σ : Sing p X) (hσ : σ ∈ c'.support):Sing p A :=
       ⟨fun t=>⟨σ t,hc σ (_fMS hσ) ⟨t,rfl⟩⟩,
        σ.continuous.subtype_mk _⟩
     refine ⟨∑ σ ∈ c'.support.attach,
       Finsupp.single (lift σ.1 σ.2) (c' σ.1),?_⟩
     rw [map_sum]
     conv_rhs=>rw [← Finsupp.sum_single c']
     change (∑ σ ∈ c'.support.attach,Finsupp.mapDomain (Sing.map (_bR A))
         (Finsupp.single (lift σ.1 σ.2) (c' σ.1))) =
       ∑ σ ∈ c'.support,Finsupp.single σ (c' σ)
     rw [← Finset.sum_attach c'.support (fun σ => Finsupp.single σ (c' σ))]
     refine Finset.sum_congr rfl fun σ _ => ?_
     rw [Finsupp.mapDomain_single];rfl
   rcases this with ⟨x,hx⟩
   exact ⟨x,Subtype.ext hx⟩
noncomputable def RelCpx (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] (A:Set X) :
   Cpx R :=
 (_bI R A).quotCpx
abbrev RelH (R:Type) [CommRing R] (n : ℕ) (X:Type) [TopologicalSpace X] (A:Set X):Type :=
 (RelCpx R X A).H n
noncomputable def RelCpx.map (R : Type) [CommRing R] {X Y : Type}
   [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
   (f:C(X,Y)) (hf:Set.MapsTo f A B):Cpx.Hom (RelCpx R X A) (RelCpx R Y B) where
 f p:=Submodule.mapQ _ _ (Finsupp.lmapDomain R R (Sing.map f)) (by
   classical
   intro c hc
   change ∀ τ,(Finsupp.mapDomain (Sing.map f) c) τ ≠ 0 → Set.range τ ⊆ B
   intro τ hτ
   have hτs : τ ∈ (Finsupp.mapDomain (Sing.map f) c).support:=Finsupp.mem_support_iff.mpr hτ
   rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτs) with ⟨σ,hσ,rfl⟩
   rintro _ ⟨t,rfl⟩
   exact hf (hc σ (_fMS hσ) ⟨t,rfl⟩))
 comm p x:=by
   refine Quotient.inductionOn' x fun c => ?_
   change Submodule.Quotient.mk ((SingCpx.map R f).f p ((SingCpx R X).d p c)) =
          Submodule.Quotient.mk ((SingCpx R Y).d p ((SingCpx.map R f).f (p+1) c))
   rw [(SingCpx.map R f).comm p c]
noncomputable def RelH.map (R : Type) [CommRing R] (n : ℕ) {X Y : Type}
   [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
   (f:C(X,Y)) (hf:Set.MapsTo f A B):RelH R n X A →ₗ[R] RelH R n Y B :=
 (RelCpx.map R f hf).mapH n
def _cq (R : Type) [CommRing R] {X ι : Type} [TopologicalSpace X]
   (𝒰 : ι → Set X) (p : ℕ):Submodule R (Sing p X →₀ R) where
 carrier := {c | ∀ σ, c σ ≠ 0 → ∃ i : ι, Set.range σ ⊆ 𝒰 i}
 zero_mem':=by simp
 add_mem' := fun {x y} hx hy σ hσ => by
   by_cases h1:x σ = 0
   · exact hy σ (by simpa [h1] using hσ)
   · exact hx σ h1
 smul_mem':=fun r x hx σ hσ =>
   hx σ fun h0=>hσ (by simp [h0])
@[simp]
lemma _bD (R : Type) [CommRing R] {X ι : Type} [TopologicalSpace X]
   (𝒰 : ι → Set X) (p : ℕ) (c:Sing p X →₀ R) :
   c ∈ _cq R 𝒰 p ↔ ∀ σ,c σ ≠ 0 → ∃ i : ι,Set.range σ ⊆ 𝒰 i:=Iff.rfl
noncomputable def _bQ (R : Type) [CommRing R] {X ι : Type} [TopologicalSpace X]
   (𝒰 : ι → Set X):Cpx.SubCpx (SingCpx R X) where
 sub p:=_cq R 𝒰 p
 d_mem p {x} hx := by
   classical
   let x':Sing (p+1) X →₀ R:=x
   intro τ hτ
   have hτs : τ ∈ (_cU R X p x').support:=Finsupp.mem_support_iff.mpr hτ
   have hxsum:x'=∑ σ ∈ x'.support,Finsupp.single σ (x' σ):=(Finsupp.sum_single x').symm
   rw [hxsum,map_sum] at hτs
   rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hτs) with ⟨σ,hσ,hτ'⟩
   have hsm:Finsupp.single σ (x' σ)=x' σ • Finsupp.single σ (1:R):=by
     rw [Finsupp.smul_single,smul_eq_mul,mul_one]
   rw [hsm,map_smul,_bF] at hτ'
   rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum (Finsupp.support_smul hτ')) with ⟨j,_,hj⟩
   have hτeq : τ = σ.face j:=by
     by_contra h
     have:=Finsupp.support_smul hj
     simp [Finsupp.mem_support_iff,h] at this
   subst hτeq
   rcases hx σ (_fMS hσ) with ⟨i,hi⟩
   refine ⟨i,?_⟩
   rintro _ ⟨t,rfl⟩
   exact hi ⟨_cn p j t,rfl⟩
lemma _aI (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A B:Set X) (p : ℕ) :
   _cq R (fun b:Bool=>if b then A else B) p =
   _ch R A p ⊔ _ch R B p:=by
 classical
 ext c
 constructor
 · intro hc
   rw [← Finsupp.sum_single c]
   change (∑ σ ∈ c.support,Finsupp.single σ (c σ)) ∈ _ch R A p ⊔ _ch R B p
   refine Submodule.sum_mem _ fun σ hσ => ?_
   rcases hc σ (_fMS hσ) with ⟨b,hb⟩
   cases b with
   | true =>
     exact Submodule.mem_sup_left fun τ hτ => by
       have : τ = σ := by by_contra h;exact hτ (Finsupp.single_eq_of_ne h)
       subst this;exact hb
   | false =>
     exact Submodule.mem_sup_right fun τ hτ => by
       have : τ = σ := by by_contra h;exact hτ (Finsupp.single_eq_of_ne h)
       subst this;exact hb
 · intro hc
   rw [Submodule.mem_sup] at hc
   rcases hc with ⟨a,ha,b,hb,rfl⟩
   intro σ hσ
   by_cases h1:a σ = 0
   · exact ⟨false,hb σ (by simpa [h1] using hσ)⟩
   · exact ⟨true,ha σ h1⟩
lemma _b5 (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A B:Set X) (p : ℕ) :
   _ch R A p ⊓ _ch R B p=_ch R (A ∩ B) p:=by
 ext c
 simp only [Submodule.mem_inf,_bm,Set.subset_inter_iff]
 exact ⟨fun ⟨ha,hb⟩ σ hσ => ⟨ha σ hσ,hb σ hσ⟩,fun h=>⟨fun σ hσ => (h σ hσ).1,fun σ hσ => (h σ hσ).2⟩⟩
noncomputable def _cB (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A B:Set X):Cpx R where
 obj p:=_ch R A p × _ch R B p
 d p:=LinearMap.prodMap ((_bI R A).toCpx.d p) ((_bI R B).toCpx.d p)
 dd p:=by
   apply LinearMap.ext;rintro ⟨a,b⟩
   exact Prod.ext (Subtype.ext (_lCF (_aN R X p) a.1))
                  (Subtype.ext (_lCF (_aN R X p) b.1))
noncomputable def _cC (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A B:Set X) :
   Cpx.SES (_bI R (A ∩ B)).toCpx (_cB R A B)
     (_bQ R (fun b:Bool=>if b then A else B)).toCpx where
 i :=
   { f := fun p =>
       { toFun := fun z =>
           (⟨z.1,fun σ hσ _ ha=>(z.2 σ hσ ha).1⟩,
            ⟨z.1,fun σ hσ _ ha=>(z.2 σ hσ ha).2⟩)
         map_add':=fun _ _=>rfl
         map_smul':=fun _ _=>rfl }
     comm:=fun _ _=>rfl }
 p :=
   { f := fun p =>
       { toFun := fun x =>
           ⟨x.1.1 - x.2.1,fun σ hσ => by
             by_cases h1:x.1.1 σ = 0
             · exact ⟨false,x.2.2 σ (by simpa [h1] using hσ)⟩
             · exact ⟨true,x.1.2 σ h1⟩⟩
         map_add':=fun x y=>Subtype.ext (by
           change (x.1.1+y.1.1) - (x.2.1+y.2.1)=(x.1.1 - x.2.1)+(y.1.1 - y.2.1);abel)
         map_smul':=fun r x=>Subtype.ext (by
           change (r • x.1.1) - (r • x.2.1)=r • (x.1.1 - x.2.1);rw [smul_sub]) }
     comm:=fun p x=>Subtype.ext (by
       change _cU R X p x.1.1 - _cU R X p x.2.1=_cU R X p (x.1.1 - x.2.1)
       rw [map_sub]) }
 i_inj p z1 z2 h:=Subtype.ext (congrArg (fun x=>x.1.1) h)
 p_surj p c:=by
   have hc:(c.1:Sing p X →₀ R) ∈ _ch R A p ⊔ _ch R B p:=by
     have h2:(c.1:Sing p X →₀ R) ∈ _cq R (fun b:Bool=>if b then A else B) p:=c.2
     rwa [_aI] at h2
   obtain ⟨a,ha,b,hb,hab⟩:=(Submodule.mem_sup (p:=_ch R A p) (p':=_ch R B p)).mp hc
   refine ⟨(⟨a,ha⟩,⟨-b,Submodule.neg_mem _ hb⟩),?_⟩
   exact Subtype.ext (by change a - (-b) = c.1; rw [sub_neg_eq_add]; exact hab)
 exact p:=by
   ext ⟨a,b⟩
   constructor
   · rintro ⟨z,hz⟩
     refine Subtype.ext ?_
     change a.1 - b.1=0
     have h1:(z.1:Sing p X →₀ R)=a.1:=congrArg (fun x=>x.1.1) hz
     have h2:(z.1:Sing p X →₀ R)=b.1:=congrArg (fun x=>x.2.1) hz
     rw [← h1,← h2];exact sub_self _
   · intro hab
     have hab':a.1 - b.1=0:=congrArg Subtype.val hab
     have heq:a.1=b.1:=sub_eq_zero.mp hab'
     refine ⟨⟨a.1,fun σ hσ _ hx=>⟨a.2 σ hσ hx,b.2 σ (by rwa [← heq]) hx⟩⟩,?_⟩
     exact Prod.ext (Subtype.ext rfl) (Subtype.ext heq)
lemma _E (R:Type) [CommRing R] (n : ℕ) (X:Type)
   [TopologicalSpace X] [IsEmpty X]:Subsingleton (SingH R n X):=by
 have hne:IsEmpty (Sing n X) :=
   ⟨fun σ => IsEmpty.false (σ ⟨Pi.single (0:Fin (n+1)) (1 : ℝ),
     ⟨fun i=>by simp [Pi.single_apply];split_ifs <;> norm_num,by simp⟩⟩)⟩
 have hsub:Subsingleton (Sing n X →₀ R) :=
   subsingleton_iff.mpr fun f g=>by ext σ;exact IsEmpty.elim hne σ
 refine subsingleton_iff.mpr fun a b => ?_
 induction a using Cpx.H_ind with | h x hx =>
 induction b using Cpx.H_ind with | h y hy =>
 congr 1;exact hsub.elim x y
noncomputable def aug (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] :
   (Sing 0 X →₀ R) →ₗ[R] R :=
 Finsupp.linearCombination R (fun _:Sing 0 X=>(1:R))
lemma _bS (R:Type) [CommRing R] (X:Type) [TopologicalSpace X]
   (x:Sing 1 X →₀ R):aug R X (_cU R X 0 x)=0:=by
 have:(aug R X).comp (_cU R X 0)=0:=by
   apply Finsupp.lhom_ext';intro σ;apply LinearMap.ext;intro r
   simp [aug,_cU,Fin.sum_univ_two]
 exact _lCF this x
noncomputable def _cZ (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] :
   SingH R 0 X →ₗ[R] R :=
 Submodule.liftQ _ ((aug R X).comp ((SingCpx R X).Z 0).subtype) (by
   rintro ⟨x,hx⟩ hx'
   rcases hx' with ⟨y,rfl⟩
   exact _bS R X y)
@[simp]
lemma _ci (R:Type) [CommRing R] (X:Type) [TopologicalSpace X]
   (x:Sing 0 X →₀ R) (hx:x ∈ (SingCpx R X).Z 0) :
   _cZ R X ((SingCpx R X).mkH 0 x hx)=aug R X x:=rfl
lemma _bw (R : Type) [CommRing R] {X Y : Type}
   [TopologicalSpace X] [TopologicalSpace Y] (f:C(X,Y)) (c:SingH R 0 X) :
   _cZ R Y (SingH.map R 0 f c)=_cZ R X c:=by
 induction c using Cpx.H_ind with | h x hx =>
 change aug R Y (Finsupp.lmapDomain R R (Sing.map f) x)=aug R X x
 have:(aug R Y).comp (Finsupp.lmapDomain R R (Sing.map f))=aug R X:=by
   apply Finsupp.lhom_ext';intro σ;apply LinearMap.ext;intro r
   simp [aug,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
 exact _lCF this x
noncomputable def _b6 (R:Type) [CommRing R] (X:Type) [TopologicalSpace X]
   [PathConnectedSpace X]:SingH R 0 X ≃ₗ[R] R:=by
 let x₀ : X:=Classical.arbitrary X
 let σ₀ : Sing 0 X:=ContinuousMap.const _ x₀
 have hbij:Function.Bijective (_cZ R X):=by
   constructor
   · rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
     intro c hc
     induction c using Cpx.H_ind with | h x hx =>
     rw [LinearMap.mem_ker] at hc
     change aug R X x=0 at hc
     rw [Cpx.mkH_eq_zero_iff]
     have hconn:∀ σ : Sing 0 X,
         Finsupp.single σ (1:R) - Finsupp.single σ₀ (1:R) ∈ (SingCpx R X).B 0:=by
       intro σ
       let e0:_cW 0:=⟨fun _=>1,by simp [stdSimplex]⟩
       obtain ⟨γ⟩:=PathConnectedSpace.joined x₀ (σ e0)
       let τ : Sing 1 X :=
         γ.toContinuousMap.comp ⟨stdSimplexHomeomorphUnitInterval,stdSimplexHomeomorphUnitInterval.continuous⟩
       refine ⟨Finsupp.single τ 1,?_⟩
       change _cU R X 0 (Finsupp.single τ 1)=_
       rw [_bF,Fin.sum_univ_two]
       simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_one,pow_one,neg_smul]
       have hf0 : τ.face 0 = σ := by
         ext s
         have hs:s=e0:=by
           ext i;fin_cases i
           have:=s.2.2;simp [e0] at this ⊢
         subst hs
         change γ (stdSimplexHomeomorphUnitInterval (_cn 0 0 e0)) = σ e0
         have:stdSimplexHomeomorphUnitInterval (_cn 0 0 e0)=1:=by
           apply Subtype.ext;change (_cn 0 0 e0) 1=1
           simp [_cn,_cA,stdSimplex.map_coe,e0,FunOnFinite.linearMap_apply_apply]
           have : ({x ∈ ({0} : Finset (Fin 1)) | x.succ = 1} : Finset (Fin 1)) = {0} := by decide
           rw [this];simp
         rw [this,γ.target]
       have hf1 : τ.face 1 = σ₀ := by
         ext s
         change γ (stdSimplexHomeomorphUnitInterval (_cn 0 1 s))=x₀
         have:stdSimplexHomeomorphUnitInterval (_cn 0 1 s)=0:=by
           apply Subtype.ext;change (_cn 0 1 s) 1=0
           simp [_cn,_cA,stdSimplex.map_coe,FunOnFinite.linearMap_apply_apply]
         rw [this,γ.source]
       rw [hf0,hf1,← sub_eq_add_neg]
     let x':Sing 0 X →₀ R:=x
     have hsub:x' - aug R X x' • Finsupp.single σ₀ (1:R) ∈ (SingCpx R X).B 0:=by
       have hxsum:x'=∑ σ ∈ x'.support,x' σ • Finsupp.single σ (1:R):=by
         conv_lhs=>rw [← Finsupp.sum_single x']
         change (∑ σ ∈ x'.support,Finsupp.single σ (x' σ))=_
         refine Finset.sum_congr rfl fun σ _=>by
           rw [Finsupp.smul_single,smul_eq_mul,mul_one]
       have haug:aug R X x'=∑ σ ∈ x'.support,x' σ := by
         conv_lhs=>rw [hxsum,map_sum]
         refine Finset.sum_congr rfl fun σ _=>by simp [aug]
       change x' - aug R X x' • Finsupp.single σ₀ (1:R) ∈ (SingCpx R X).B 0
       have heq_sub:x' - aug R X x' • Finsupp.single σ₀ (1:R) =
           ∑ σ ∈ x'.support,x' σ • (Finsupp.single σ (1:R) - Finsupp.single σ₀ (1:R)):=by
         rw [haug,Finset.sum_smul]
         calc x' - ∑ σ ∈ x'.support,x' σ • Finsupp.single σ₀ (1:R)
             = (∑ σ ∈ x'.support,x' σ • Finsupp.single σ (1:R)) -
               ∑ σ ∈ x'.support,x' σ • Finsupp.single σ₀ (1:R):=congrArg (· - _) hxsum
           _=∑ σ ∈ x'.support,(x' σ • Finsupp.single σ (1:R) -
                 x' σ • Finsupp.single σ₀ (1:R)):=(Finset.sum_sub_distrib _ _).symm
           _=_:=Finset.sum_congr rfl fun σ _=>(smul_sub _ _ _).symm
       rw [heq_sub]
       exact Submodule.sum_mem _ fun σ _=>Submodule.smul_mem _ _ (hconn σ)
     have hc':aug R X x'=0:=hc
     rwa [hc',zero_smul,sub_zero] at hsub
   · intro r
     exact ⟨(SingCpx R X).mkH 0 (r • Finsupp.single σ₀ 1) trivial,by
       change aug R X (r • Finsupp.single σ₀ 1)=r
       simp [aug]⟩
 exact LinearEquiv.ofBijective (_cZ R X) hbij
private lemma _bB {R α M : Type} [CommRing R] [AddCommGroup M] [Module R M]
   {f g : (α →₀ R) →ₗ[R] M} (h : ∀ a, f (Finsupp.single a 1) = g (Finsupp.single a 1)) : f = g :=
 Finsupp.lhom_ext' fun a=>LinearMap.ext_ring (h a)
def _cb (p : ℕ) (j:Fin (p+1)) (k:Fin (p+2)):Fin (p+1) :=
 if h:k.val ≤ j.val then ⟨k.val,Nat.lt_succ_of_le (le_trans h (Nat.le_of_lt_succ j.isLt))⟩
 else ⟨k.val - 1,by omega⟩
noncomputable def _cd (p : ℕ) (j:Fin (p+1)):C(_cW (p+1),unitInterval) where
 toFun t:=⟨∑ k:Fin (p+2),if j.val < k.val then t k else 0,by
   constructor
   · exact Finset.sum_nonneg fun k _=>by split_ifs;exact t.2.1 k;exact le_rfl
   · calc ∑ k:Fin (p+2),(if j.val < k.val then t k else 0)
         ≤ ∑ k:Fin (p+2),t k:=Finset.sum_le_sum fun k _=>by
           split_ifs;exact le_rfl;exact t.2.1 k
       _=1:=t.2.2⟩
 continuous_toFun:=Continuous.subtype_mk (continuous_finsetSum _ fun k _=>by
   split_ifs
   · exact (continuous_apply k).comp continuous_subtype_val
   · exact continuous_const) _
noncomputable def _cc (p : ℕ) (j:Fin (p+1)):C(_cW (p+1),unitInterval × _cW p) :=
 (_cd p j).prodMk (_cA (_cb p j))
lemma _P {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1))
   (P:Fin (b+1) → Prop) [DecidablePred P] (t:_cW a) :
   (∑ k:Fin (b+1),if P k then (stdSimplex.map f t) k else 0) =
   ∑ m:Fin (a+1),if P (f m) then t m else 0:=by
 have hcoord:∀ k:Fin (b+1),(stdSimplex.map f t) k =
     ∑ m:Fin (a+1),if f m=k then t m else 0:=by
   intro k
   change (FunOnFinite.linearMap ℝ ℝ f) t k=_
   simp [FunOnFinite.linearMap_apply_apply,Finset.sum_filter]
 simp_rw [hcoord]
 trans ∑ m:Fin (a+1),∑ k:Fin (b+1),if P k then (if f m=k then t m else 0) else 0
 · trans ∑ k:Fin (b+1),∑ m:Fin (a+1),if P k then (if f m=k then t m else 0) else 0
   · refine Finset.sum_congr rfl fun k _=>by split_ifs <;> simp
   · exact Finset.sum_comm
 · refine Finset.sum_congr rfl fun m _=>by
     trans ∑ k:Fin (b+1),if f m=k then (if P k then t m else 0) else 0
     · refine Finset.sum_congr rfl fun k _=>by split_ifs <;> rfl
     · simp [Finset.sum_ite_eq]
lemma _i {p : ℕ} (j : Fin (p + 2)) (i : Fin (p + 3))
   (h:i.val < j.val) :
   _cb (p+1) j ∘ i.succAbove =
   (⟨i.val,by omega⟩:Fin (p+2)).succAbove ∘ _cb p (⟨j.val - 1,by omega⟩:Fin (p+1)):=by
 funext k;apply Fin.ext
 have hv1:(i.succAbove k).val=if k.val < i.val then k.val else k.val+1:=by
   dsimp [Fin.succAbove];by_cases hk:k.castSucc < i
   · have:k.val < i.val:=hk;simp [hk,this]
   · have:¬ k.val < i.val:=hk;simp [hk,this]
 have hv2:∀ m:Fin (p+1),
     ((⟨i.val,by omega⟩:Fin (p+2)).succAbove m).val=if m.val < i.val then m.val else m.val+1:=by
   intro m;dsimp [Fin.succAbove];by_cases hm:m.castSucc < ⟨i.val,by omega⟩
   · have:m.val < i.val:=hm;simp [hm,this]
   · have:¬ m.val < i.val:=hm;simp [hm,this]
 dsimp [Function.comp_apply,_cb]
 rw [hv2]
 by_cases h1:(i.succAbove k).val ≤ j.val <;> by_cases h2:k.val ≤ j.val - 1
 · simp only [h2,↓reduceDIte,hv1]
   split_ifs <;> dsimp only <;> omega
 · exfalso;rw [hv1] at h1;split_ifs at h1 <;> omega
 · exfalso;rw [hv1] at h1;split_ifs at h1 <;> omega
 · simp only [h2,↓reduceDIte,hv1]
   by_cases hki:k.val < i.val
   · rw [hv1,if_pos hki] at h1;exfalso;omega
   · rw [hv1,if_neg hki] at h1
     simp only [hki,↓reduceIte,show ¬ k.val+1 ≤ j.val by omega,↓reduceDIte,
       show ¬ k.val - 1 < i.val by omega];omega
lemma _h {p : ℕ} (j : Fin (p + 2)) (i : Fin (p + 3))
   (h:j.val+1 < i.val) :
   _cb (p+1) j ∘ i.succAbove =
   (⟨i.val - 1,by omega⟩:Fin (p+2)).succAbove ∘ _cb p (⟨j.val,by omega⟩:Fin (p+1)):=by
 funext k;apply Fin.ext
 have hv1:(i.succAbove k).val=if k.val < i.val then k.val else k.val+1:=by
   dsimp [Fin.succAbove];by_cases hk:k.castSucc < i
   · have:k.val < i.val:=hk;simp [hk,this]
   · have:¬ k.val < i.val:=hk;simp [hk,this]
 have hv2:∀ m:Fin (p+1),
     ((⟨i.val - 1,by omega⟩:Fin (p+2)).succAbove m).val=if m.val < i.val - 1 then m.val else m.val+1:=by
   intro m;dsimp [Fin.succAbove];by_cases hm:m.castSucc < ⟨i.val - 1,by omega⟩
   · have:m.val < i.val - 1:=hm;simp [hm,this]
   · have:¬ m.val < i.val - 1:=hm;simp [hm,this]
 dsimp [Function.comp_apply,_cb]
 rw [hv2]
 by_cases h1:(i.succAbove k).val ≤ j.val <;> by_cases h2:k.val ≤ j.val
 · simp only [h1,h2,↓reduceDIte];rw [hv1];split_ifs <;> omega
 · exfalso;rw [hv1] at h1;split_ifs at h1 <;> omega
 · exfalso;rw [hv1] at h1;split_ifs at h1 <;> omega
 · simp only [h1,h2,↓reduceDIte];rw [hv1];split_ifs <;> omega
lemma _x {p : ℕ} (j : Fin (p + 2)) (i : Fin (p + 3))
   (h:i.val < j.val) :
   (_cd (p+1) j).comp (_cn (p+1) i) =
   _cd p (⟨j.val - 1,by omega⟩:Fin (p+1)):=by
 ext t
 change (∑ k:Fin (p+3),if j.val < k.val then (stdSimplex.map i.succAbove t) k else 0) =
        (∑ m:Fin (p+2),if j.val - 1 < m.val then t m else 0)
 rw [_P]
 refine Finset.sum_congr rfl fun m _ => ?_
 have hv:(i.succAbove m).val=if m.val < i.val then m.val else m.val+1:=by
   dsimp [Fin.succAbove];by_cases hm:m.castSucc < i
   · have:m.val < i.val:=hm;simp [hm,this]
   · have:¬ m.val < i.val:=hm;simp [hm,this]
 have:(j.val < (i.succAbove m).val) ↔ (j.val - 1 < m.val):=by rw [hv];split_ifs <;> omega
 simp [this]
lemma _w {p : ℕ} (j : Fin (p + 2)) (i : Fin (p + 3))
   (h:j.val+1 < i.val) :
   (_cd (p+1) j).comp (_cn (p+1) i) =
   _cd p (⟨j.val,by omega⟩:Fin (p+1)):=by
 ext t
 change (∑ k:Fin (p+3),if j.val < k.val then (stdSimplex.map i.succAbove t) k else 0) =
        (∑ m:Fin (p+2),if j.val < m.val then t m else 0)
 rw [_P]
 refine Finset.sum_congr rfl fun m _ => ?_
 have hv:(i.succAbove m).val=if m.val < i.val then m.val else m.val+1:=by
   dsimp [Fin.succAbove];by_cases hm:m.castSucc < i
   · have:m.val < i.val:=hm;simp [hm,this]
   · have:¬ m.val < i.val:=hm;simp [hm,this]
 have:(j.val < (i.succAbove m).val) ↔ (j.val < m.val):=by rw [hv];split_ifs <;> omega
 simp [this]
lemma _aa {p : ℕ} :
   (_cc p 0).comp (_cn p 0) =
   (ContinuousMap.const _ (1:unitInterval)).prodMk (ContinuousMap.id _):=by
 ext t k
 · change (∑ r:Fin (p+2),if 0 < r.val then (stdSimplex.map (0:Fin (p+2)).succAbove t) r else 0)=1
   rw [_P]
   have h1:∀ m:Fin (p+1),0 < ((0:Fin (p+2)).succAbove m).val:=fun m=>by
     simp
   simp_rw [if_pos (h1 _)]
   exact t.2.2
 · change ((_cA (_cb p 0)).comp (_cA (0:Fin (p+2)).succAbove) t) k=t k
   rw [_bC]
   have hid:_cb p 0 ∘ (0:Fin (p+2)).succAbove=id:=by
     funext m;ext;simp [_cb]
   rw [hid,_bW];rfl
lemma _9 {p : ℕ} :
   (_cc p (Fin.last p)).comp (_cn p (Fin.last (p+1))) =
   (ContinuousMap.const _ (0:unitInterval)).prodMk (ContinuousMap.id _):=by
 ext t k
 · change (∑ r:Fin (p+2),if p < r.val then (stdSimplex.map (Fin.last (p+1)).succAbove t) r else 0)=0
   rw [_P]
   refine Finset.sum_eq_zero fun m _ => ?_
   have hm:¬ p < ((Fin.last (p+1)).succAbove m).val:=by simp [Fin.succAbove_last];omega
   exact if_neg hm
 · change ((_cA (_cb p (Fin.last p))).comp (_cA (Fin.last (p+1)).succAbove) t) k=t k
   rw [_bC]
   have hid:_cb p (Fin.last p) ∘ (Fin.last (p+1)).succAbove=id:=by
     funext m;ext;simp [_cb,Fin.succAbove_last,Nat.le_of_lt_succ m.isLt]
   rw [hid,_bW];rfl
lemma _al {p : ℕ} (j : Fin p) :
   (_cc p j.castSucc).comp (_cn p j.succ.castSucc) =
   (_cc p j.succ).comp (_cn p j.succ.castSucc):=by
 ext t k
 · change (∑ r:Fin (p+2),if j.val < r.val then (stdSimplex.map j.succ.castSucc.succAbove t) r else 0) =
          (∑ r:Fin (p+2),if j.val+1 < r.val then (stdSimplex.map j.succ.castSucc.succAbove t) r else 0)
   rw [_P,_P]
   refine Finset.sum_congr rfl fun m _ => ?_
   have hne:(j.succ.castSucc.succAbove m).val ≠ j.val+1 :=
     fun h=>Fin.succAbove_ne j.succ.castSucc m (Fin.ext h)
   have hiff:(j.val < (j.succ.castSucc.succAbove m).val) ↔ (j.val+1 < (j.succ.castSucc.succAbove m).val):=by omega
   by_cases hc:j.val < (j.succ.castSucc.succAbove m).val
   · rw [if_pos hc,if_pos (hiff.mp hc)]
   · rw [if_neg hc,if_neg (mt hiff.mpr hc)]
 · change ((_cA (_cb p j.castSucc)).comp (_cA j.succ.castSucc.succAbove) t) k =
          ((_cA (_cb p j.succ)).comp (_cA j.succ.castSucc.succAbove) t) k
   rw [_bC,_bC]
   have hfun:_cb p j.castSucc ∘ j.succ.castSucc.succAbove =
       _cb p j.succ ∘ j.succ.castSucc.succAbove:=by
     funext m;apply Fin.ext
     dsimp [_cb]
     have hne:(j.succ.castSucc.succAbove m).val ≠ j.val+1 :=
       fun h=>Fin.succAbove_ne j.succ.castSucc m (Fin.ext h)
     split_ifs <;> simp_all [Fin.val_castSucc,Fin.val_succ] <;> omega
   rw [hfun]
noncomputable def _bn (R : Type) [CommRing R] {X Y : Type}
   [TopologicalSpace X] [TopologicalSpace Y] (H:C(unitInterval × X,Y)) :
   Cpx.Homotopy
     (SingCpx.map R (H.comp ((ContinuousMap.const _ (1:unitInterval)).prodMk (ContinuousMap.id X))))
     (SingCpx.map R (H.comp ((ContinuousMap.const _ (0:unitInterval)).prodMk (ContinuousMap.id X)))) where
 s p:=Finsupp.linearCombination R fun σ : Sing p X =>
   ∑ j:Fin (p+1),(-1:R) ^ j.val •
     Finsupp.single (H.comp (((ContinuousMap.id unitInterval).prodMap σ).comp (_cc p j))) 1
 zero x:=by
   have:((SingCpx R Y).d 0).comp (Finsupp.linearCombination R fun σ : Sing 0 X =>
     ∑ j:Fin 1,(-1:R) ^ j.val •
       Finsupp.single (H.comp (((ContinuousMap.id unitInterval).prodMap σ).comp (_cc 0 j))) 1) =
     (SingCpx.map R (H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id X)))).f 0 -
     (SingCpx.map R (H.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id X)))).f 0:=by
     apply _bB;intro σ
     have h0:Sing.face (H.comp (((ContinuousMap.id unitInterval).prodMap σ).comp (_cc 0 0))) 0 =
         Sing.map (H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id X))) σ := by
       dsimp [Sing.face,Sing.map]
       have hp:=_aa (p:=0)
       ext t;exact congrArg H (congrArg (fun f=>((ContinuousMap.id unitInterval).prodMap σ) (f t)) hp)
     have h1:Sing.face (H.comp (((ContinuousMap.id unitInterval).prodMap σ).comp (_cc 0 0))) 1 =
         Sing.map (H.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id X))) σ := by
       dsimp [Sing.face,Sing.map]
       have hp:=_9 (p:=0)
       ext t;exact congrArg H (congrArg (fun f=>((ContinuousMap.id unitInterval).prodMap σ) (f t)) hp)
     change _cU R Y 0 (Finsupp.linearCombination R _ (Finsupp.single σ 1)) =
       (SingCpx.map R (H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id X)))).f 0 (Finsupp.single σ 1) -
       (SingCpx.map R (H.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id X)))).f 0 (Finsupp.single σ 1)
     rw [Finsupp.linearCombination_single,one_smul,Fin.sum_univ_one,Fin.val_zero,pow_zero,one_smul,
       _bF,Fin.sum_univ_two,Fin.val_zero,pow_zero,one_smul,Fin.val_one,pow_one,neg_smul,
       h0,h1,← sub_eq_add_neg]
     simp only [one_smul,SingCpx.map,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
   exact _lCF this x
 succ p x:=by
   let P (q : ℕ):(Sing q X →₀ R) →ₗ[R] (Sing (q+1) Y →₀ R) :=
     Finsupp.linearCombination R fun σ : Sing q X =>
       ∑ j:Fin (q+1),(-1:R) ^ j.val •
         Finsupp.single (H.comp (((ContinuousMap.id unitInterval).prodMap σ).comp (_cc q j))) 1
   have hmain:(_cU R Y (p+1)).comp (P (p+1))+(P p).comp (_cU R X p) =
     (SingCpx.map R (H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id X)))).f (p+1) -
     (SingCpx.map R (H.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id X)))).f (p+1):=by
     apply _bB;intro σ
     let f (j:Fin (p+2)) (i:Fin (p+3)):Sing (p+1) Y :=
       Sing.face (H.comp (((ContinuousMap.id unitInterval).prodMap σ).comp (_cc (p+1) j))) i
     let g (i:Fin (p+2)) (j:Fin (p+1)):Sing (p+1) Y :=
       H.comp (((ContinuousMap.id unitInterval).prodMap (σ.face i)).comp (_cc p j))
     let A1:=∑ j:Fin (p+2),∑ i:Fin (p+3),
       (-1:R) ^ (j.val+i.val) • Finsupp.single (f j i) (1:R)
     let A2:=∑ i:Fin (p+2),∑ j:Fin (p+1),
       (-1:R) ^ (i.val+j.val) • Finsupp.single (g i j) (1:R)
     have hA1:(∑ j:Fin (p+2),(-1:R) ^ j.val •
         ∑ i:Fin (p+3),(-1:R) ^ i.val • Finsupp.single (f j i) (1:R))=A1:=by
       refine Finset.sum_congr rfl fun j _ => ?_
       rw [Finset.smul_sum];refine Finset.sum_congr rfl fun i _ => ?_;rw [smul_smul,pow_add]
     have hA2:(∑ i:Fin (p+2),(-1:R) ^ i.val •
         ∑ j:Fin (p+1),(-1:R) ^ j.val • Finsupp.single (g i j) (1:R))=A2:=by
       refine Finset.sum_congr rfl fun i _ => ?_
       rw [Finset.smul_sum];refine Finset.sum_congr rfl fun j _ => ?_;rw [smul_smul,pow_add]
     simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,
       P,Finsupp.linearCombination_single,one_smul,map_sum,map_smul,
       _bF,SingCpx.map,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
     change (∑ j:Fin (p+2),(-1:R) ^ j.val •
         ∑ i:Fin (p+3),(-1:R) ^ i.val • Finsupp.single (f j i) (1:R)) +
       (∑ i:Fin (p+2),(-1:R) ^ i.val •
         ∑ j:Fin (p+1),(-1:R) ^ j.val • Finsupp.single (g i j) (1:R))=_
     rw [hA1,hA2]
     let S_lt:=Finset.univ.filter fun x:Fin (p+2) × Fin (p+3)=>x.2.val < x.1.val
     let S_gt:=Finset.univ.filter fun x:Fin (p+2) × Fin (p+3)=>x.1.val+1 < x.2.val
     let T_lt:=Finset.univ.filter fun x:Fin (p+2) × Fin (p+1)=>x.1.val ≤ x.2.val
     let T_gt:=Finset.univ.filter fun x:Fin (p+2) × Fin (p+1)=>x.2.val < x.1.val
     let term1 (x:Fin (p+2) × Fin (p+3)) :=
       (-1:R) ^ (x.1.val+x.2.val) • Finsupp.single (f x.1 x.2) (1:R)
     let term2 (x:Fin (p+2) × Fin (p+1)) :=
       (-1:R) ^ (x.1.val+x.2.val) • Finsupp.single (g x.1 x.2) (1:R)
     have hA1_split:A1=(∑ j:Fin (p+2),term1 (j,j.castSucc)) +
         (∑ j:Fin (p+2),term1 (j,j.succ)) +
         (∑ x ∈ S_lt,term1 x)+(∑ x ∈ S_gt,term1 x):=by
       dsimp only [A1];rw [← Fintype.sum_prod_type']
       let D1:=Finset.univ.image fun j:Fin (p+2)=>(j,j.castSucc)
       let D2:=Finset.univ.image fun j:Fin (p+2)=>(j,j.succ)
       have hD1:∑ x ∈ D1,term1 x=∑ j:Fin (p+2),term1 (j,j.castSucc) :=
         Finset.sum_image fun _ _ _ _ h=>(Prod.mk.inj h).1
       have hD2:∑ x ∈ D2,term1 x=∑ j:Fin (p+2),term1 (j,j.succ) :=
         Finset.sum_image fun _ _ _ _ h=>(Prod.mk.inj h).1
       rw [← hD1,← hD2,← Finset.sum_union,← Finset.sum_union,← Finset.sum_union]
       · congr 1;ext ⟨j,i⟩
         simp only [Finset.mem_union,D1,D2,S_lt,S_gt,Finset.mem_image,Finset.mem_univ,
           Finset.mem_filter,true_and,Prod.mk.injEq]
         constructor
         · intro _
           by_cases h1:i.val < j.val
           · exact Or.inl (Or.inr h1)
           · by_cases h2:i.val=j.val
             · exact Or.inl (Or.inl (Or.inl ⟨j,rfl,Fin.ext h2.symm⟩))
             · by_cases h3:i.val=j.val+1
               · exact Or.inl (Or.inl (Or.inr ⟨j,rfl,Fin.ext h3.symm⟩))
               · exact Or.inr (by omega)
         · intro _;trivial
       · rw [Finset.disjoint_left];intro ⟨j,i⟩ h1 h2
         simp only [Finset.mem_union,D1,D2,S_lt,S_gt,Finset.mem_image,Finset.mem_filter,
           Finset.mem_univ,true_and,Prod.mk.injEq] at h1 h2
         rcases h1 with (⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩) | hlt <;> simp_all [Fin.val_castSucc,Fin.val_succ] <;> omega
       · rw [Finset.disjoint_left];intro ⟨j,i⟩ h1 h2
         simp only [Finset.mem_union,D1,D2,S_lt,Finset.mem_image,Finset.mem_filter,
           Finset.mem_univ,true_and,Prod.mk.injEq] at h1 h2
         rcases h1 with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ <;> simp_all [Fin.val_castSucc,Fin.val_succ] <;> omega
       · rw [Finset.disjoint_left];intro ⟨j,i⟩ h1 h2
         simp only [D1,D2,Finset.mem_image,Finset.mem_univ,true_and,Prod.mk.injEq] at h1 h2
         rcases h1 with ⟨j1,rfl,rfl⟩;rcases h2 with ⟨j2,rfl,he⟩
         have:=congrArg Fin.val he;simp [Fin.val_castSucc,Fin.val_succ] at this
     have hA2_split:A2=(∑ x ∈ T_lt,term2 x)+(∑ x ∈ T_gt,term2 x):=by
       dsimp only [A2];rw [← Fintype.sum_prod_type',← Finset.sum_union]
       · congr 1;ext ⟨i,j⟩
         simp only [T_lt,T_gt,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
         exact ⟨fun _=>le_or_gt i.val j.val,fun _=>trivial⟩
       · rw [Finset.disjoint_left];intro ⟨i,j⟩ h1 h2
         simp only [T_lt,T_gt,Finset.mem_filter,Finset.mem_univ,true_and] at h1 h2
         omega
     have hcanc_lt:∑ x ∈ S_lt,term1 x = -∑ x ∈ T_lt,term2 x:=by
       rw [← Finset.sum_neg_distrib]
       refine Finset.sum_bij (fun x hx =>
         (⟨x.2.val,by simp only [S_lt,Finset.mem_filter,Finset.mem_univ,true_and] at hx;have:=x.1.isLt;omega⟩,
          ⟨x.1.val - 1,by simp only [S_lt,Finset.mem_filter,Finset.mem_univ,true_and] at hx;have:=x.1.isLt;omega⟩))
         ?_ ?_ ?_ ?_
       · intro ⟨j,i⟩ hx
         simp only [S_lt,T_lt,Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
         change i.val ≤ j.val - 1;have:=j.isLt;omega
       · intro ⟨j1,i1⟩ h1 ⟨j2,i2⟩ h2 heq
         simp only [S_lt,Finset.mem_filter,Finset.mem_univ,true_and] at h1 h2
         simp only [Prod.mk.injEq,Fin.mk.injEq] at heq
         have h2:j1.val - 1=j2.val - 1:=heq.2
         have hj1:j1.val=(j1.val - 1)+1:=(Nat.sub_add_cancel (by omega)).symm
         have hj2:j2.val=(j2.val - 1)+1:=(Nat.sub_add_cancel (by omega)).symm
         exact Prod.ext (Fin.ext (by rw [hj1,hj2,h2])) (Fin.ext heq.1)
       · intro ⟨i,j⟩ hy
         simp only [T_lt,Finset.mem_filter,Finset.mem_univ,true_and] at hy
         refine ⟨(j.succ,i.castSucc),?_,?_⟩
         · simp only [S_lt,Finset.mem_filter,Finset.mem_univ,true_and,Fin.val_castSucc,Fin.val_succ];omega
         · ext <;> simp
       · intro ⟨j,i⟩ hx
         simp only [S_lt,Finset.mem_filter,Finset.mem_univ,true_and] at hx
         dsimp only [term1,term2]
         have hfg:f j i=g ⟨i.val,by omega⟩ ⟨j.val - 1,by omega⟩:=by
           dsimp [f,g,Sing.face]
           ext t;apply congrArg H;apply Prod.ext
           · exact congrArg (fun φ => φ t) (_x j i hx)
           · apply congrArg σ
             have hp:=_i j i hx
             change (_cA (_cb (p+1) j)) (_cA i.succAbove t) =
                    (_cA (⟨i.val,by omega⟩:Fin (p+2)).succAbove) (_cA (_cb p ⟨j.val - 1,by omega⟩) t)
             rw [show _cA (_cb (p+1) j) (_cA i.succAbove t) =
               _cA (_cb (p+1) j ∘ i.succAbove) t from by rw [← _bC];rfl,
               show _cA (⟨i.val,by omega⟩:Fin (p+2)).succAbove (_cA (_cb p ⟨j.val - 1,by omega⟩) t) =
               _cA ((⟨i.val,by omega⟩:Fin (p+2)).succAbove ∘ _cb p ⟨j.val - 1,by omega⟩) t from by
                 rw [← _bC];rfl,hp]
         have hsign:(-1:R) ^ (j.val+i.val) = -((-1:R) ^ (i.val+(j.val - 1))):=by
           have:j.val+i.val=(i.val+(j.val - 1))+1:=by omega
           rw [this,pow_succ,mul_neg_one]
         rw [hfg,hsign,neg_smul]
     have hcanc_gt:∑ x ∈ S_gt,term1 x = -∑ x ∈ T_gt,term2 x:=by
       rw [← Finset.sum_neg_distrib]
       refine Finset.sum_bij (fun x hx =>
         (⟨x.2.val - 1,by simp only [S_gt,Finset.mem_filter,Finset.mem_univ,true_and] at hx;omega⟩,
          ⟨x.1.val,by simp only [S_gt,Finset.mem_filter,Finset.mem_univ,true_and] at hx;omega⟩))
         ?_ ?_ ?_ ?_
       · intro ⟨j,i⟩ hx
         simp only [S_gt,T_gt,Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
         change j.val < i.val - 1;omega
       · intro ⟨j1,i1⟩ h1 ⟨j2,i2⟩ h2 heq
         simp only [S_gt,Finset.mem_filter,Finset.mem_univ,true_and] at h1 h2
         simp only [Prod.mk.injEq,Fin.mk.injEq] at heq
         have h1:i1.val - 1=i2.val - 1:=heq.1
         have hi1:i1.val=(i1.val - 1)+1:=(Nat.sub_add_cancel (by omega)).symm
         have hi2:i2.val=(i2.val - 1)+1:=(Nat.sub_add_cancel (by omega)).symm
         exact Prod.ext (Fin.ext heq.2) (Fin.ext (by rw [hi1,hi2,h1]))
       · intro ⟨i,j⟩ hy
         simp only [T_gt,Finset.mem_filter,Finset.mem_univ,true_and] at hy
         refine ⟨(j.castSucc,i.succ),?_,?_⟩
         · simp only [S_gt,Finset.mem_filter,Finset.mem_univ,true_and,Fin.val_castSucc,Fin.val_succ];omega
         · ext <;> simp
       · intro ⟨j,i⟩ hx
         simp only [S_gt,Finset.mem_filter,Finset.mem_univ,true_and] at hx
         dsimp only [term1,term2]
         have hfg:f j i=g ⟨i.val - 1,by omega⟩ ⟨j.val,by omega⟩:=by
           dsimp [f,g,Sing.face]
           ext t;apply congrArg H;apply Prod.ext
           · exact congrArg (fun φ => φ t) (_w j i hx)
           · apply congrArg σ
             have hp:=_h j i hx
             change (_cA (_cb (p+1) j)) (_cA i.succAbove t) =
                    (_cA (⟨i.val - 1,by omega⟩:Fin (p+2)).succAbove) (_cA (_cb p ⟨j.val,by omega⟩) t)
             rw [show _cA (_cb (p+1) j) (_cA i.succAbove t) =
               _cA (_cb (p+1) j ∘ i.succAbove) t from by rw [← _bC];rfl,
               show _cA (⟨i.val - 1,by omega⟩:Fin (p+2)).succAbove (_cA (_cb p ⟨j.val,by omega⟩) t) =
               _cA ((⟨i.val - 1,by omega⟩:Fin (p+2)).succAbove ∘ _cb p ⟨j.val,by omega⟩) t from by
                 rw [← _bC];rfl,hp]
         have hsign:(-1:R) ^ (j.val+i.val) = -((-1:R) ^ (i.val - 1+j.val)):=by
           have:j.val+i.val=(i.val - 1+j.val)+1:=by omega
           rw [this,pow_succ,mul_neg_one]
         rw [hfg,hsign,neg_smul]
     have hdiag:(∑ j:Fin (p+2),term1 (j,j.castSucc)) +
         (∑ j:Fin (p+2),term1 (j,j.succ)) =
         Finsupp.single (Sing.map (H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id X))) σ) (1:R) -
         Finsupp.single (Sing.map (H.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id X))) σ) (1:R):=by
       have ht1:∀ j:Fin (p+2),term1 (j,j.castSucc)=Finsupp.single (f j j.castSucc) (1:R):=fun j=>by
         change (-1:R) ^ (j.val+j.val) • _=_
         rw [← two_mul,pow_mul,neg_one_sq,one_pow,one_smul]
       have ht2:∀ j:Fin (p+2),term1 (j,j.succ) = -Finsupp.single (f j j.succ) (1:R):=fun j=>by
         change (-1:R) ^ (j.val+(j.val+1)) • _=_
         rw [show j.val+(j.val+1)=2 * j.val+1 by omega,
           pow_succ,pow_mul,neg_one_sq,one_pow,one_mul,neg_one_smul]
       simp_rw [ht1,ht2]
       rw [Fin.sum_univ_succ (fun j=>Finsupp.single (f j j.castSucc) (1:R)),
           Fin.sum_univ_castSucc (fun j => -Finsupp.single (f j j.succ) (1:R))]
       have hmid:(∑ j:Fin (p+1),Finsupp.single (f j.succ j.succ.castSucc) (1:R)) +
           (∑ j:Fin (p+1),-Finsupp.single (f j.castSucc j.castSucc.succ) (1:R))=0:=by
         rw [← Finset.sum_add_distrib]
         refine Finset.sum_eq_zero fun j _ => ?_
         have heq:f j.succ j.succ.castSucc=f j.castSucc j.castSucc.succ:=by
           dsimp [f,Sing.face];ext t
           have hm:=congrArg (fun φ => φ t) (_al j)
           exact congrArg H (congrArg ((ContinuousMap.id unitInterval).prodMap σ) hm.symm)
         rw [heq,add_neg_cancel]
       have hf0:f 0 (0:Fin (p+2)).castSucc =
           Sing.map (H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id X))) σ := by
         dsimp [f,Sing.face,Sing.map];ext t
         have hp:=congrArg (fun φ => φ t) (_aa (p:=p+1))
         exact congrArg H (congrArg ((ContinuousMap.id unitInterval).prodMap σ) hp)
       have hfl:f (Fin.last (p+1)) (Fin.last (p+1)).succ =
           Sing.map (H.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id X))) σ := by
         dsimp [f,Sing.face,Sing.map];ext t
         have hp:=congrArg (fun φ => φ t) (_9 (p:=p+1))
         exact congrArg H (congrArg ((ContinuousMap.id unitInterval).prodMap σ) hp)
       rw [hf0,hfl]
       rw [show (Finsupp.single (Sing.map (H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id X))) σ) (1:R) +
             ∑ j:Fin (p+1),Finsupp.single (f j.succ j.succ.castSucc) (1:R)) +
             ((∑ j:Fin (p+1),-Finsupp.single (f j.castSucc j.castSucc.succ) (1:R)) +
              -Finsupp.single (Sing.map (H.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id X))) σ) (1:R)) =
           Finsupp.single (Sing.map (H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id X))) σ) (1:R) +
             ((∑ j:Fin (p+1),Finsupp.single (f j.succ j.succ.castSucc) (1:R)) +
              (∑ j:Fin (p+1),-Finsupp.single (f j.castSucc j.castSucc.succ) (1:R))) +
             -Finsupp.single (Sing.map (H.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id X))) σ) (1:R) by abel,
           hmid,add_zero,sub_eq_add_neg]
     rw [hA1_split,hA2_split,hcanc_lt,hcanc_gt]
     calc (∑ j:Fin (p+2),term1 (j,j.castSucc))+(∑ j:Fin (p+2),term1 (j,j.succ)) +
           -∑ x ∈ T_lt,term2 x + -∑ x ∈ T_gt,term2 x +
           ((∑ x ∈ T_lt,term2 x)+(∑ x ∈ T_gt,term2 x))
         = (∑ j:Fin (p+2),term1 (j,j.castSucc))+(∑ j:Fin (p+2),term1 (j,j.succ)):=by abel
       _=_:=hdiag
   exact _lCF hmain x
lemma SingH.map_eq_of_homotopic (R : Type) [CommRing R] (n : ℕ) {X Y : Type}
   [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)} (h : f.Homotopic g) :
   SingH.map R n f=SingH.map R n g:=by
 obtain ⟨H⟩:=h
 have ht:=_bn R H.toContinuousMap
 have h1:H.toContinuousMap.comp ((ContinuousMap.const _ (1:unitInterval)).prodMk (ContinuousMap.id X))=g:=by
   ext x;exact H.apply_one x
 have h0:H.toContinuousMap.comp ((ContinuousMap.const _ (0:unitInterval)).prodMk (ContinuousMap.id X))=f:=by
   ext x;exact H.apply_zero x
 have heq:=ht.mapH_eq n
 rw [h1,h0] at heq
 exact heq.symm
noncomputable def SingH.ofHomotopyEquiv (R : Type) [CommRing R] (n : ℕ) {X Y : Type}
   [TopologicalSpace X] [TopologicalSpace Y] (e:ContinuousMap.HomotopyEquiv X Y) :
   SingH R n X ≃ₗ[R] SingH R n Y :=
 LinearEquiv.ofLinear (SingH.map R n e.toFun) (SingH.map R n e.invFun)
   (by rw [← SingH.map_comp,SingH.map_eq_of_homotopic R n e.right_inv,SingH.map_id])
   (by rw [← SingH.map_comp,SingH.map_eq_of_homotopic R n e.left_inv,SingH.map_id])
lemma _b (R:Type) [CommRing R] (n : ℕ) (X:Type)
   [TopologicalSpace X] [ContractibleSpace X] (hn:0 < n) :
   Subsingleton (SingH R n X):=by
 let e:SingH R n X ≃ₗ[R] SingH R n PUnit :=
   SingH.ofHomotopyEquiv R n (Classical.choice (ContractibleSpace.hequiv_unit X))
 refine e.toEquiv.subsingleton_congr.mpr ?_
 let σ (m : ℕ):Sing m PUnit:=ContinuousMap.const _ PUnit.unit
 have huniq:∀ m (τ : Sing m PUnit),τ = σ m:=fun _ _=>by ext
 have:∀ k,(SingCpx R PUnit).Z (k+1) ≤ (SingCpx R PUnit).B (k+1):=by
   intro k c hc
   have hd:∀ m (r:R),_cU R PUnit m (Finsupp.single (σ (m+1)) r) =
       (∑ i:Fin (m+2),(-1:R) ^ i.val) • Finsupp.single (σ m) r:=by
     intro m r
     have hsm:Finsupp.single (σ (m+1)) r=r • Finsupp.single (σ (m+1)) (1:R):=by
       rw [Finsupp.smul_single,smul_eq_mul,mul_one]
     rw [hsm,map_smul,_bF,Finset.smul_sum]
     have hface:∀ i:Fin (m+2),(σ (m+1)).face i = σ m:=fun _=>by ext
     have hface_smul:∀ i:Fin (m+2),r • (-1:R) ^ i.val • Finsupp.single ((σ (m+1)).face i) (1:R)=(-1:R) ^ i.val • Finsupp.single (σ m) r:=fun i=>by rw [hface i,smul_comm,Finsupp.smul_single,smul_eq_mul,mul_one]
     rw [Finset.sum_congr rfl fun i _=>hface_smul i,← Finset.sum_smul]
   have hc_eq:(c:Sing (k+1) PUnit →₀ R)=Finsupp.single (σ (k+1)) (c (σ (k+1))):=by
     change (c:Sing (k+1) PUnit →₀ R)=_
     ext τ;rw [huniq (k+1) τ];simp
   have hsum_even:∀ m : ℕ,∑ i:Fin (2 * m+3),(-1:R) ^ i.val=1:=by
     intro m;induction m with
     | zero=>simp [Fin.sum_univ_three]
     | succ m ih =>
       rw [show 2 * (m+1)+3=(2 * m+3)+2 by omega,Fin.sum_univ_castSucc,
         Fin.sum_univ_castSucc]
       have hsum_eq:(∑ i:Fin (2 * m+3),(-1:R) ^ i.castSucc.castSucc.val)=1:=ih
       have h1:(-1:R) ^ (Fin.last (2 * m+3)).castSucc.val = -1:=by
         change (-1:R) ^ (2 * m+3) = -1
         rw [show 2 * m+3=2 * (m+1)+1 by omega,pow_succ,pow_mul,neg_one_sq,one_pow,one_mul]
       have h2:(-1:R) ^ (Fin.last (2 * m+4)).val=1:=by
         change (-1:R) ^ (2 * m+4)=1
         rw [show 2 * m+4=2 * (m+2) by omega,pow_mul,neg_one_sq,one_pow]
       rw [hsum_eq,h1,h2];ring
   by_cases hev:Even k
   · have hsum:∑ i:Fin (k+3),(-1:R) ^ i.val=1:=by
       rcases hev with ⟨m,rfl⟩
       rw [show m+m+3=2 * m+3 by omega];exact hsum_even m
     refine ⟨Finsupp.single (σ (k+2)) ((c:Sing (k+1) PUnit →₀ R) (σ (k+1))),?_⟩
     change _cU R PUnit (k+1) _=(c:Sing (k+1) PUnit →₀ R)
     rw [hd (k+1),hsum,one_smul,← hc_eq]
   · have hodd:Odd k:=Nat.not_even_iff_odd.mp hev
     have hsum:∑ i:Fin (k+2),(-1:R) ^ i.val=1:=by
       rcases hodd with ⟨m,rfl⟩
       rw [show 2 * m+1+2=2 * m+3 by omega];exact hsum_even m
     have hck:_cU R PUnit k (c:Sing (k+1) PUnit →₀ R)=0:=hc
     rw [hc_eq,hd k,hsum,one_smul] at hck
     have hr:(c:Sing (k+1) PUnit →₀ R) (σ (k+1))=0:=by
       simpa using congrArg (fun f:Sing k PUnit →₀ R=>f (σ k)) hck
     have hc0:(c:Sing (k+1) PUnit →₀ R)=0:=by rw [hc_eq,hr,Finsupp.single_zero]
     exact ⟨0, by change _cU R PUnit (k + 1) 0 = (c : Sing (k + 1) PUnit →₀ R); rw [map_zero, hc0]⟩
 cases n with
 | zero=>omega
 | succ k =>
   refine subsingleton_iff.mpr fun a b => ?_
   induction a using Cpx.H_ind with | h x hx =>
   induction b using Cpx.H_ind with | h y hy =>
   rw [Cpx.mkH_eq_mkH_iff]
   exact this k ((SingCpx R PUnit).Z (k+1) |>.sub_mem hx hy)
noncomputable def _c0 {p q : ℕ} (w : Fin (p + 1) → _cW q) : _cW q :=
 ⟨fun j=>((p+1 : ℝ)⁻¹) * ∑ i:Fin (p+1),w i j,by
   constructor
   · intro j;exact mul_nonneg (inv_nonneg.mpr (by positivity))
       (Finset.sum_nonneg fun i _=>(w i).2.1 j)
   · rw [← Finset.mul_sum,Finset.sum_comm]
     have h1:∀ i:Fin (p+1),(∑ j:Fin (q+1),(w i:Fin (q+1) → ℝ) j)=1:=fun i=>(w i).2.2
     simp_rw [h1,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
     have hp:(p+1 : ℝ) ≠ 0:=by positivity
     rw [Nat.cast_add,Nat.cast_one];exact inv_mul_cancel₀ hp⟩
noncomputable def _ct {p q : ℕ} (w : Fin (p + 1) → _cW q) : Sing p (_cW q) where
 toFun t:=⟨fun j=>∑ i:Fin (p+1),t i * w i j,by
   constructor
   · intro j;exact Finset.sum_nonneg fun i _=>mul_nonneg (t.2.1 i) ((w i).2.1 j)
   · rw [Finset.sum_comm]
     have h1:∀ i:Fin (p+1),(∑ j:Fin (q+1),t i * w i j)=t i:=fun i=>by
       rw [← Finset.mul_sum,show (∑ j:Fin (q+1),w i j)=1 from (w i).2.2,mul_one]
     simp_rw [h1]
     exact t.2.2⟩
 continuous_toFun:=Continuous.subtype_mk (continuous_pi fun j =>
   continuous_finsetSum _ fun i _ =>
     ((continuous_apply i).comp continuous_subtype_val).mul continuous_const) _
noncomputable def _cz (p : ℕ):Fin (p+1) → _cW p :=
 fun i=>⟨Pi.single i 1,single_mem_stdSimplex ℝ i⟩
lemma _aQ (p : ℕ):_ct (_cz p)=ContinuousMap.id (_cW p):=by
 ext t j
 change (∑ i:Fin (p+1),t.1 i * Pi.single (M:=fun _ => ℝ) i 1 j)=t.1 j
 simp [Pi.single_apply]
lemma _bv {p q : ℕ} (w : Fin (p + 2) → _cW q) (i : Fin (p + 2)) :
   (_ct w).face i=_ct (w ∘ i.succAbove):=by
 ext t j
 change (∑ k:Fin (p+2),(stdSimplex.map i.succAbove t).1 k * (w k).1 j) =
        (∑ m:Fin (p+1),t.1 m * (w (i.succAbove m)).1 j)
 have hcoord:∀ k:Fin (p+2),(stdSimplex.map i.succAbove t).1 k =
     ∑ m:Fin (p+1),if i.succAbove m=k then t.1 m else 0:=fun k=>by
   change (FunOnFinite.linearMap ℝ ℝ i.succAbove) t.1 k=_
   simp [FunOnFinite.linearMap_apply_apply,Finset.sum_filter]
 simp_rw [hcoord,Finset.sum_mul]
 rw [Finset.sum_comm]
 refine Finset.sum_congr rfl fun m _=>by simp [ite_mul]
noncomputable def _cV {p q : ℕ} (w : Fin (p + 1) → _cW q) : ℝ :=
 (Finset.univ.sup' ⟨(0,0),Finset.mem_univ _⟩ fun ij:Fin (p+1) × Fin (p+1) =>
   ‖(w ij.1:Fin (q+1) → ℝ) - (w ij.2:Fin (q+1) → ℝ)‖)
lemma _bf {p q : ℕ} (w : Fin (p + 1) → _cW q) (i j : Fin (p + 1)) :
   ‖(w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)‖ ≤ _cV w :=
 Finset.le_sup' (f:=fun ij:Fin (p+1) × Fin (p+1) =>
   ‖(w ij.1:Fin (q+1) → ℝ) - (w ij.2:Fin (q+1) → ℝ)‖) (Finset.mem_univ (i,j))
lemma _bJ {p q : ℕ} (w : Fin (p + 1) → _cW q) : 0 ≤ _cV w :=
 le_trans (norm_nonneg _) (_bf w 0 0)
lemma _bt {p q : ℕ} (w : Fin (p + 2) → _cW q) (i : Fin (p + 2)) :
   _cV (w ∘ i.succAbove) ≤ _cV w :=
 Finset.sup'_le _ _ fun ⟨a,b⟩ _=>_bf w (i.succAbove a) (i.succAbove b)
lemma _aH {p q : ℕ} (w : Fin (p + 1) → _cW q) (x : _cW q)
   (hx:∃ t:_cW p,_ct w t=x) :
   ‖(_c0 w:Fin (q+1) → ℝ) - (x:Fin (q+1) → ℝ)‖ ≤
   ((p : ℝ) / (p+1 : ℝ)) * _cV w:=by
 have hvert:∀ j:Fin (p+1),
     ‖(_c0 w:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)‖ ≤
     ((p : ℝ) / (p+1 : ℝ)) * _cV w:=by
   intro j
   have hp:(p+1 : ℝ) ≠ 0:=by positivity
   have hdiff:(_c0 w:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ) =
       ((p+1 : ℝ)⁻¹) • ∑ i:Fin (p+1),((w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)):=by
     ext m
     simp only [Pi.sub_apply,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
     change ((p+1 : ℝ)⁻¹) * (∑ i,(w i).1 m) - (w j).1 m =
            ((p+1 : ℝ)⁻¹) * ∑ i,((w i).1 m - (w j).1 m)
     rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
       nsmul_eq_mul,mul_sub,Nat.cast_add,Nat.cast_one,inv_mul_cancel_left₀ hp]
   rw [hdiff,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
   have hsum : ‖∑ i:Fin (p+1),((w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ))‖ ≤
       ∑ i ∈ Finset.univ.erase j,‖(w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)‖ := by
     calc ‖∑ i:Fin (p+1),((w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ))‖
         ≤ ∑ i:Fin (p+1),‖(w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)‖ := norm_sum_le _ _
       _ = ‖(w j:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)‖ +
           ∑ i ∈ Finset.univ.erase j,‖(w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)‖ :=
             (Finset.add_sum_erase Finset.univ (fun i => ‖(w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)‖)
               (Finset.mem_univ j)).symm
       _=∑ i ∈ Finset.univ.erase j,‖(w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)‖ := by simp
   calc ((p+1 : ℝ)⁻¹) * ‖∑ i:Fin (p+1),((w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ))‖
       ≤ ((p+1 : ℝ)⁻¹) * ∑ i ∈ Finset.univ.erase j,_cV w:=by
         gcongr;exact le_trans hsum (Finset.sum_le_sum fun i _=>_bf w i j)
     _=((p+1 : ℝ)⁻¹) * ((p : ℝ) * _cV w):=by
         rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,
           Fintype.card_fin,Nat.add_sub_cancel,nsmul_eq_mul]
     _=((p : ℝ) / (p+1 : ℝ)) * _cV w:=by ring
 rcases hx with ⟨t,rfl⟩
 have hdiff:(_c0 w:Fin (q+1) → ℝ) - (_ct w t:Fin (q+1) → ℝ) =
     ∑ j:Fin (p+1),t j • ((_c0 w:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)):=by
   ext m
   simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
   change (_c0 w).1 m - ∑ j,t.1 j * (w j).1 m=∑ j,t.1 j * ((_c0 w).1 m - (w j).1 m)
   simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,t.2.2,one_mul]
 rw [hdiff]
 calc ‖∑ j:Fin (p+1),t j • ((_c0 w:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ))‖
     ≤ ∑ j:Fin (p+1),‖t j • ((_c0 w:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ))‖ := norm_sum_le _ _
   _=∑ j:Fin (p+1),t.1 j * ‖(_c0 w:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)‖ := by
       refine Finset.sum_congr rfl fun j _=>by
         rw [norm_smul,show ‖t j‖ = t.1 j from Real.norm_of_nonneg (t.2.1 j)]
   _ ≤ ∑ j:Fin (p+1),t.1 j * (((p : ℝ) / (p+1 : ℝ)) * _cV w) :=
       Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (hvert j) (t.2.1 j)
   _=((p : ℝ) / (p+1 : ℝ)) * _cV w:=by
       rw [← Finset.sum_mul,show (∑ j:Fin (p+1),t.1 j)=1 from t.2.2,one_mul]
lemma _T {p q : ℕ} (w : Fin (p + 1) → _cW q) (s t : _cW p) :
   dist (_ct w s) (_ct w t) ≤ _cV w:=by
 change ‖(_ct w s:Fin (q+1) → ℝ) - (_ct w t:Fin (q+1) → ℝ)‖ ≤ _cV w
 have hdiff:(_ct w s:Fin (q+1) → ℝ) - (_ct w t:Fin (q+1) → ℝ) =
     ∑ i:Fin (p+1),∑ j:Fin (p+1),
       (s i * t j) • ((w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ)):=by
   ext m
   simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
   change (∑ i,s.1 i * (w i).1 m) - (∑ j,t.1 j * (w j).1 m) =
          ∑ i,∑ j,s.1 i * t.1 j * ((w i).1 m - (w j).1 m)
   have hs1:(∑ i:Fin (p+1),s.1 i)=1:=s.2.2
   have ht1:(∑ j:Fin (p+1),t.1 j)=1:=t.2.2
   have hL:(∑ i:Fin (p+1),∑ j:Fin (p+1),s.1 i * t.1 j * (w i).1 m) =
       ∑ i:Fin (p+1),s.1 i * (w i).1 m:=Finset.sum_congr rfl fun i _=>by
     rw [← Finset.sum_mul,← Finset.mul_sum,ht1,mul_one]
   have hR:(∑ i:Fin (p+1),∑ j:Fin (p+1),s.1 i * t.1 j * (w j).1 m) =
       ∑ j:Fin (p+1),t.1 j * (w j).1 m:=by
     rw [Finset.sum_comm];refine Finset.sum_congr rfl fun j _ => ?_
     rw [← Finset.sum_mul,← Finset.sum_mul,hs1,one_mul]
   simp_rw [mul_sub,Finset.sum_sub_distrib,hL,hR]
 rw [hdiff]
 calc ‖∑ i,∑ j,(s i * t j) • ((w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ))‖
     ≤ ∑ i,‖∑ j,(s i * t j) • ((w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ))‖ := norm_sum_le _ _
   _ ≤ ∑ i,∑ j,‖(s i * t j) • ((w i:Fin (q+1) → ℝ) - (w j:Fin (q+1) → ℝ))‖ :=
       Finset.sum_le_sum fun i _=>norm_sum_le _ _
   _ ≤ ∑ i,∑ j,(s.1 i * t.1 j) * _cV w :=
       Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>by
         rw [norm_smul,show ‖s i * t j‖ = s.1 i * t.1 j from Real.norm_of_nonneg (mul_nonneg (s.2.1 i) (t.2.1 j))]
         exact mul_le_mul_of_nonneg_left (_bf w i j) (mul_nonneg (s.2.1 i) (t.2.1 j))
   _=_cV w:=by
       have ht1:(∑ j:Fin (p+1),t.1 j)=1:=t.2.2
       have hs1:(∑ i:Fin (p+1),s.1 i)=1:=s.2.2
       have:∀ i:Fin (p+1),(∑ j:Fin (p+1),s.1 i * t.1 j * _cV w)=s.1 i * _cV w:=fun i=>by
         rw [← Finset.sum_mul,← Finset.mul_sum,ht1,mul_one]
       simp_rw [this];rw [← Finset.sum_mul,hs1,one_mul]
noncomputable def _cw (R : Type) [CommRing R] {p q : ℕ} (v : _cW q) :
   ((Fin (p+1) → _cW q) →₀ R) →ₗ[R] ((Fin (p+2) → _cW q) →₀ R) :=
 Finsupp.lmapDomain R R (fun w:Fin (p+1) → _cW q=>Fin.cons v w)
noncomputable def _c1 (R : Type) [CommRing R] {p q : ℕ} :
   ((Fin (p+2) → _cW q) →₀ R) →ₗ[R] ((Fin (p+1) → _cW q) →₀ R) :=
 Finsupp.linearCombination R fun w:Fin (p+2) → _cW q =>
   ∑ i:Fin (p+2),(-1:R) ^ i.val • Finsupp.single (w ∘ i.succAbove) 1
noncomputable def _cx (R : Type) [CommRing R] {p q : ℕ} :
   ((Fin (p+1) → _cW q) →₀ R) →ₗ[R] (Sing p (_cW q) →₀ R) :=
 Finsupp.lmapDomain R R _ct
lemma _bA (R : Type) [CommRing R] {p q : ℕ} (c : (Fin (p + 2) → _cW q) →₀ R) :
   _cx R (_c1 R c)=(SingCpx R (_cW q)).d p (_cx R c):=by
 have:(_cx R (p:=p) (q:=q)).comp (_c1 R) =
     (_cU R (_cW q) p).comp (_cx R):=by
   apply _bB;intro w
   simp only [LinearMap.comp_apply,_c1,_cx,
     Finsupp.linearCombination_single,one_smul,map_sum,map_smul,Finsupp.lmapDomain_apply,
     Finsupp.mapDomain_single,_bF]
   refine Finset.sum_congr rfl fun i _ => ?_
   rw [_bv]
 exact _lCF this c
lemma _ar (R : Type) [CommRing R] {q : ℕ} (v : _cW q)
   (c:(Fin 1 → _cW q) →₀ R) :
   _c1 R (_cw R v c)=c - (Finsupp.linearCombination R (fun _=>(1:R)) c) •
     Finsupp.single (fun _:Fin 1=>v) 1:=by
 have:(_c1 R (p:=0) (q:=q)).comp (_cw R v) =
     LinearMap.id - (Finsupp.linearCombination R (fun _=>(1:R))).smulRight
       (Finsupp.single (fun _:Fin 1=>v) 1):=by
   apply _bB;intro w
   simp only [LinearMap.comp_apply,_cw,Finsupp.lmapDomain_apply,
     Finsupp.mapDomain_single,_c1,Finsupp.linearCombination_single,one_smul,
     Fin.sum_univ_two,Fin.val_zero,pow_zero,Fin.val_one,pow_one,neg_smul,
     LinearMap.sub_apply,LinearMap.id_apply,LinearMap.smulRight_apply]
   have h0:Fin.cons v w ∘ (0:Fin 2).succAbove=w:=by funext i;fin_cases i;rfl
   have h1:Fin.cons v w ∘ (1:Fin 2).succAbove=fun _=>v:=by funext i;fin_cases i;rfl
   rw [Fin.sum_univ_two,Fin.val_zero,pow_zero,one_smul,Fin.val_one,pow_one,neg_smul,one_smul,h0,h1,← sub_eq_add_neg]
 exact _lCF this c
lemma _aq (R : Type) [CommRing R] {p q : ℕ} (v : _cW q)
   (c:(Fin (p+2) → _cW q) →₀ R) :
   _c1 R (_cw R v c)=c - _cw R v (_c1 R c):=by
 have:(_c1 R (p:=p+1) (q:=q)).comp (_cw R v) =
     LinearMap.id - (_cw R v).comp (_c1 R):=by
   apply _bB;intro w
   simp only [LinearMap.comp_apply,_cw,Finsupp.lmapDomain_apply,
     Finsupp.mapDomain_single,_c1,Finsupp.linearCombination_single,one_smul,
     LinearMap.sub_apply,LinearMap.id_apply,map_sum,map_smul]
   have h0:Fin.cons v w ∘ (0:Fin (p+3)).succAbove=w:=by
     funext i;simp [Fin.succAbove_zero]
   rw [Fin.sum_univ_succ,h0,Fin.val_zero,pow_zero,one_smul,sub_eq_add_neg,← Finset.sum_neg_distrib]
   congr 1
   refine Finset.sum_congr rfl fun i _ => ?_
   have hi:Fin.cons v w ∘ i.succ.succAbove=Fin.cons v (w ∘ i.succAbove):=by
     funext k
     refine Fin.cases ?_ ?_ k
     · simp [Fin.succAbove_ne_zero_zero]
     · intro m
       change Fin.cons (α := fun _=>_cW q) v w (i.succ.succAbove m.succ)=w (i.succAbove m)
       rw [show i.succ.succAbove m.succ=(i.succAbove m).succ from by simp [Fin.succAbove];split_ifs <;> rfl];rfl
   rw [hi,Fin.val_succ,pow_succ,mul_neg_one,neg_smul]
 exact _lCF this c
lemma _b7 (R : Type) [CommRing R] {p q : ℕ} (c : (Fin (p + 3) → _cW q) →₀ R) :
   _c1 R (_c1 R c)=0:=by
 have:(_c1 R (p:=p) (q:=q)).comp (_c1 R (p:=p+1))=0:=by
   apply _bB;intro w
   simp only [LinearMap.comp_apply,LinearMap.zero_apply,Finsupp.lsingle_apply,
     _c1,Finsupp.linearCombination_single,one_smul,map_sum,map_smul]
   let S:=Finset.univ.filter fun x:Fin (p+3) × Fin (p+2)=>x.2.castSucc < x.1
   let T:=Finset.univ.filter fun x:Fin (p+3) × Fin (p+2)=>x.1 ≤ x.2.castSucc
   have hrew:(∑ j:Fin (p+3),(-1:R) ^ j.val •
       ∑ i:Fin (p+2),(-1:R) ^ i.val • Finsupp.single (w ∘ j.succAbove ∘ i.succAbove) (1:R)) =
     (∑ x ∈ S,(-1:R) ^ (x.1.val+x.2.val) • Finsupp.single (w ∘ x.1.succAbove ∘ x.2.succAbove) (1:R)) +
     (∑ x ∈ T,(-1:R) ^ (x.1.val+x.2.val) • Finsupp.single (w ∘ x.1.succAbove ∘ x.2.succAbove) (1:R)):=by
     trans ∑ x:Fin (p+3) × Fin (p+2),
         (-1:R) ^ (x.1.val+x.2.val) • Finsupp.single (w ∘ x.1.succAbove ∘ x.2.succAbove) (1:R)
     · rw [Fintype.sum_prod_type]
       refine Finset.sum_congr rfl fun j _ => ?_
       rw [Finset.smul_sum];refine Finset.sum_congr rfl fun i _ => ?_;rw [smul_smul,pow_add]
     · rw [← Finset.sum_union]
       · congr 1;ext ⟨j,i⟩;simp only [S,T,Finset.mem_union,Finset.mem_filter,
           Finset.mem_univ,true_and]
         exact ⟨fun _=>lt_or_ge i.castSucc j,fun _=>trivial⟩
       · rw [Finset.disjoint_left];intro ⟨j,i⟩ hS hT
         simp only [S,T,Finset.mem_filter,Finset.mem_univ,true_and] at hS hT
         exact not_le_of_gt hS hT
   change (∑ j:Fin (p+3),(-1:R) ^ j.val • ∑ i:Fin (p+2),(-1:R) ^ i.val • Finsupp.single (w ∘ j.succAbove ∘ i.succAbove) (1:R))=0
   rw [hrew]
   have hbij:∑ x ∈ S,(-1:R) ^ (x.1.val+x.2.val) •
         Finsupp.single (w ∘ x.1.succAbove ∘ x.2.succAbove) (1:R) =
       -∑ x ∈ T,(-1:R) ^ (x.1.val+x.2.val) •
         Finsupp.single (w ∘ x.1.succAbove ∘ x.2.succAbove) (1:R):=by
     rw [← Finset.sum_neg_distrib]
     refine Finset.sum_bij (fun x hx=>(x.2.castSucc,x.1.pred (by
       simp only [S,Finset.mem_filter,Finset.mem_univ,true_and] at hx
       intro h;rw [h] at hx;exact Fin.not_lt_zero _ hx))) ?_ ?_ ?_ ?_
     · intro ⟨j,i⟩ hx
       simp only [S,T,Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
       change i.val ≤ j.val - 1;rw [Fin.lt_def] at hx;change i.val < j.val at hx;omega
     · intro ⟨j1,i1⟩ h1 ⟨j2,i2⟩ h2 heq
       simp only [Prod.mk.injEq] at heq
       exact Prod.ext (by simpa using congrArg Fin.succ heq.2) (Fin.castSucc_injective _ heq.1)
     · intro ⟨j,i⟩ hy
       simp only [T,Finset.mem_filter,Finset.mem_univ,true_and] at hy
       refine ⟨(i.succ,j.castPred (by
         intro h;have:j.val=p+2:=congrArg Fin.val h;have:=i.isLt
         exact absurd hy (by change ¬ j.val ≤ i.val; omega))),
         ?_,by ext <;> simp⟩
       simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
       change (j.castPred _).castSucc < i.succ;rw [Fin.castSucc_castPred]
       exact Fin.lt_def.mpr (Nat.lt_succ_of_le hy)
     · intro ⟨j,i⟩ hx
       simp only [S,Finset.mem_filter,Finset.mem_univ,true_and] at hx
       set j':=j.pred (by intro h;rw [h] at hx;exact Fin.not_lt_zero _ hx)
       have hjj:j=j'.succ:=(Fin.succ_pred j _).symm
       have hle:i.val ≤ j'.val:=by
         have:i.val < j.val:=hx
         have:j.val=j'.val+1:=by rw [hjj];rfl
         omega
       have hcomp:j.succAbove ∘ i.succAbove=i.castSucc.succAbove ∘ j'.succAbove:=by
         funext k;apply Fin.ext
         rw [hjj]
         dsimp [Function.comp_apply,Fin.succAbove]
         split_ifs <;> simp_all [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] <;> omega
       have hsign:(-1:R) ^ (j.val+i.val) = -((-1:R) ^ (i.castSucc.val+j'.val)):=by
         have:j.val+i.val=(i.castSucc.val+j'.val)+1:=by
           have:j.val=j'.val+1:=by rw [hjj];rfl
           rw [this,Fin.val_castSucc];omega
         rw [this,pow_succ,mul_neg_one]
       rw [show w ∘ j.succAbove ∘ i.succAbove=w ∘ (j.succAbove ∘ i.succAbove) from rfl,
         hcomp,hsign,neg_smul]
   rw [hbij,neg_add_cancel]
 exact _lCF this c
noncomputable def _cS (R : Type) [CommRing R] {q : ℕ} :
   ∀ p : ℕ,((Fin (p+1) → _cW q) →₀ R) →ₗ[R] ((Fin (p+1) → _cW q) →₀ R)
 | 0=>LinearMap.id
 | p+1=>Finsupp.linearCombination R fun w:Fin (p+2) → _cW q =>
     _cw R (_c0 w) (_cS R p (_c1 R (Finsupp.single w 1)))
lemma _b2 (R : Type) [CommRing R] {q : ℕ} :
   ∀ (p : ℕ) (c:(Fin (p+2) → _cW q) →₀ R),
     _c1 R (_cS R (p+1) c)=_cS R p (_c1 R c)
 | 0,c=>by
   have:(_c1 R (p:=0) (q:=q)).comp (_cS R 1)=(_cS R 0).comp (_c1 R):=by
     apply _bB;intro w
     simp only [LinearMap.comp_apply,_cS,Finsupp.linearCombination_single,
       one_smul,LinearMap.id_apply]
     rw [_ar (R:=R) (q:=q)]
     have hε : Finsupp.linearCombination R (fun _=>(1:R)) (_c1 R (Finsupp.single w 1))=0:=by
       simp [_c1,Fin.sum_univ_two]
     rw [hε,zero_smul,sub_zero]
   exact _lCF this c
 | p+1,c=>by
   have:(_c1 R (p:=p+1) (q:=q)).comp (_cS R (p+2)) =
       (_cS R (p+1)).comp (_c1 R):=by
     apply _bB;intro w
     simp only [LinearMap.comp_apply,_cS,Finsupp.linearCombination_single,
       one_smul]
     change _c1 R (_cw R (_c0 w) (_cS R (p+1) (_c1 R (Finsupp.single w 1)))) =
       _cS R (p+1) (_c1 R (Finsupp.single w 1))
     rw [_aq,_b2 R p,_b7,map_zero,map_zero,sub_zero]
   exact _lCF this c
noncomputable def _cX (R : Type) [CommRing R] {q : ℕ} :
   ∀ p : ℕ,((Fin (p+1) → _cW q) →₀ R) →ₗ[R] ((Fin (p+2) → _cW q) →₀ R)
 | 0=>0
 | p+1=>Finsupp.linearCombination R fun w:Fin (p+2) → _cW q =>
     _cw R (_c0 w)
       (Finsupp.single w 1 - _cS R (p+1) (Finsupp.single w 1) -
         _cX R p (_c1 R (Finsupp.single w 1)))
lemma _a5 (R : Type) [CommRing R] {q : ℕ} (c : (Fin 1 → _cW q) →₀ R) :
   _c1 R (_cX R 0 c)=c - _cS R 0 c:=by
 simp [_cX,_cS]
lemma _a4 (R : Type) [CommRing R] {q : ℕ} :
   ∀ (p : ℕ) (c:(Fin (p+2) → _cW q) →₀ R),
     _c1 R (_cX R (p+1) c)+_cX R p (_c1 R c)=c - _cS R (p+1) c
 | 0,c=>by
   have:(_c1 R (p:=1) (q:=q)).comp (_cX R 1)+(_cX R 0).comp (_c1 R) =
       LinearMap.id - _cS R 1:=by
     apply _bB;intro w
     simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,
       LinearMap.id_apply,_cX,Finsupp.linearCombination_single,
       one_smul,LinearMap.zero_apply,add_zero]
     have hsd:_c1 R (_cS R (0+1) (Finsupp.single w 1))=_cS R 0 (_c1 R (Finsupp.single w 1)) :=
       _b2 R 0 (Finsupp.single w 1)
     rw [_aq,sub_zero,
       map_sub,hsd,show _cS R 0=LinearMap.id from rfl,LinearMap.id_apply,sub_self,map_zero,sub_zero]
   exact _lCF this c
 | p+1,c=>by
   have:(_c1 R (p:=p+2) (q:=q)).comp (_cX R (p+2))+(_cX R (p+1)).comp (_c1 R) =
       LinearMap.id - _cS R (p+2):=by
     apply _bB;intro w
     simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,
       LinearMap.id_apply,_cX,Finsupp.linearCombination_single,
       one_smul]
     change _c1 R (_cw R (_c0 w) (Finsupp.single w 1 - _cS R (p+2) (Finsupp.single w 1) - _cX R (p+1) (_c1 R (Finsupp.single w 1)))) +
         _cX R (p+1) (_c1 R (Finsupp.single w 1))=Finsupp.single w 1 - _cS R (p+2) (Finsupp.single w 1)
     have hsd:_c1 R (_cS R (p+2) (Finsupp.single w 1))=_cS R (p+1) (_c1 R (Finsupp.single w 1)) :=
       _b2 R (p+1) (Finsupp.single w 1)
     rw [_aq,map_sub,map_sub,map_sub,hsd]
     have hih:=_a4 R p (_c1 R (Finsupp.single w 1))
     rw [_b7,map_zero,add_zero] at hih
     have hT:_c1 R (_cX R (p+1) (_c1 R (Finsupp.single w 1))) =
         _c1 R (Finsupp.single w 1) - _cS R (p+1) (_c1 R (Finsupp.single w 1)):=hih
     rw [hT];simp only [map_sub,sub_self,zero_sub,map_neg,neg_neg];abel
   exact _lCF this c
lemma _ab (R : Type) [CommRing R] {q : ℕ} :
   ∀ (p : ℕ) (w:Fin (p+1) → _cW q) (u:Fin (p+1) → _cW q),
     u ∈ (_cS R p (Finsupp.single w 1)).support →
     (∀ i,∃ t:_cW p,_ct w t=u i) ∧
     _cV u ≤ ((p : ℝ) / (p+1 : ℝ)) * _cV w
 | 0,w,u,hu=>by
   simp only [_cS,LinearMap.id_apply] at hu
   have heq:u=w:=by
     by_contra h;simp [Finsupp.mem_support_iff,h] at hu
   subst heq
   refine ⟨fun i=>⟨⟨Pi.single i 1,single_mem_stdSimplex ℝ i⟩,?_⟩,?_⟩
   · ext m;change (∑ j:Fin 1,Pi.single (M:=fun _ => ℝ) i 1 j * (u j).1 m)=(u i).1 m
     rw [Fin.sum_univ_one,Fin.eq_zero i];simp
   · have:_cV u=0:=le_antisymm
       (Finset.sup'_le _ _ fun ⟨a,b⟩ _=>by rw [Fin.eq_zero a,Fin.eq_zero b,sub_self,norm_zero])
       (_bJ u)
     simp [this]
 | p+1,w,u,hu=>by
   simp only [_cS,Finsupp.linearCombination_single,one_smul,_cw,
     Finsupp.lmapDomain_apply] at hu
   rcases Finset.mem_image.mp (Finsupp.mapDomain_support hu) with ⟨u',hu',rfl⟩
   have hd_mem:∃ i:Fin (p+2),u' ∈ (_cS R p (Finsupp.single (w ∘ i.succAbove) 1)).support:=by
     simp only [_c1,Finsupp.linearCombination_single,one_smul,map_sum,map_smul] at hu'
     rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hu') with ⟨i,_,hi⟩
     exact ⟨i,Finsupp.support_smul hi⟩
   rcases hd_mem with ⟨i,hi⟩
   have ⟨hin_face,hdiam_face⟩:=_ab R p (w ∘ i.succAbove) u' hi
   have hin_w:∀ k:Fin (p+1),∃ t:_cW (p+1),_ct w t=u' k:=fun k=>by
     rcases hin_face k with ⟨t,ht⟩
     refine ⟨_cn p i t,?_⟩
     change (_ct w).face i t=u' k
     rw [_bv];exact ht
   have hcoeff_mono:((p : ℝ) / (p+1 : ℝ)) ≤ (((p+1 : ℕ) : ℝ) / (((p+1 : ℕ) : ℝ)+1)):=by
     push_cast;rw [div_le_div_iff₀ (by positivity) (by positivity)];linarith
   refine ⟨fun k => ?_,?_⟩
   · refine Fin.cases ?_ (fun m=>hin_w m) k
     refine ⟨⟨fun _=>((p+2 : ℝ)⁻¹),by
       constructor
       · intro _;exact inv_nonneg.mpr (by positivity)
       · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
         have:(p+2 : ℝ) ≠ 0:=by positivity
         rw [show (↑(p+2) : ℝ)=(p+2 : ℝ) by push_cast;ring];exact mul_inv_cancel₀ this⟩,?_⟩
     ext m;change (∑ r:Fin (p+2),((p+2 : ℝ)⁻¹) * (w r).1 m) =
       ((↑(p+1)+1 : ℝ)⁻¹) * ∑ r:Fin (p+2),(w r).1 m
     rw [← Finset.mul_sum];congr 2;push_cast;ring
   · refine Finset.sup'_le _ _ fun ⟨a,b⟩ _ => ?_
     refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
     · change ‖(_c0 w:Fin (q+1) → ℝ) - (_c0 w:Fin (q+1) → ℝ)‖ ≤ _
       rw [sub_self,norm_zero]
       exact mul_nonneg (div_nonneg (by positivity) (by positivity)) (_bJ w)
     · exact _aH w (u' b') (hin_w b')
     · rw [norm_sub_rev]
       exact _aH w (u' a') (hin_w a')
     · calc ‖(u' a':Fin (q+1) → ℝ) - (u' b':Fin (q+1) → ℝ)‖
           ≤ _cV u':=_bf u' a' b'
         _ ≤ ((p : ℝ) / (p+1 : ℝ)) * _cV (w ∘ i.succAbove):=hdiam_face
         _ ≤ (((p+1 : ℕ) : ℝ) / (((p+1 : ℕ) : ℝ)+1)) * _cV w :=
             mul_le_mul hcoeff_mono (_bt w i) (_bJ _)
               (div_nonneg (by positivity) (by positivity))
noncomputable def _cf (R : Type) [CommRing R] {p q : ℕ} :
   ℕ → ((Fin (p+1) → _cW q) →₀ R) →ₗ[R] ((Fin (p+1) → _cW q) →₀ R)
 | 0=>LinearMap.id
 | m+1=>(_cS R p).comp (_cf R m)
lemma _V (R : Type) [CommRing R] {p q : ℕ} (m : ℕ)
   (w:Fin (p+1) → _cW q) (u:Fin (p+1) → _cW q)
   (hu:u ∈ (_cf R m (Finsupp.single w 1)).support) :
   _cV u ≤ (((p : ℝ) / (p+1 : ℝ)) ^ m) * _cV w:=by
 induction m generalizing u with
 | zero =>
   simp only [_cf,LinearMap.id_apply,pow_zero,one_mul] at hu ⊢
   have:u=w:=by by_contra h;simp [Finsupp.mem_support_iff,h] at hu
   rw [this]
 | succ m ih =>
   simp only [_cf,LinearMap.comp_apply] at hu
   set c:=_cf R m (Finsupp.single w 1)
   have hc:c=∑ v ∈ c.support,c v • Finsupp.single v (1:R):=by
     conv_lhs=>rw [← Finsupp.sum_single c,Finsupp.sum]
     refine Finset.sum_congr rfl fun v _=>by rw [Finsupp.smul_single,smul_eq_mul,mul_one]
   rw [hc,map_sum] at hu
   rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hu) with ⟨v,hv,huv⟩
   rw [map_smul] at huv
   have hvu:=(_ab R p w |> fun _=>_ab R p v u
     (Finsupp.support_smul huv)).2
   have hvw:=ih v hv
   calc _cV u ≤ ((p : ℝ) / (p+1 : ℝ)) * _cV v:=hvu
     _ ≤ ((p : ℝ) / (p+1 : ℝ)) * ((((p : ℝ) / (p+1 : ℝ)) ^ m) * _cV w) :=
         mul_le_mul_of_nonneg_left hvw (div_nonneg (by positivity) (by positivity))
     _=(((p : ℝ) / (p+1 : ℝ)) ^ (m+1)) * _cV w:=by rw [pow_succ'];ring
private lemma _bx {q k r : ℕ} (φ : Fin (q + 1) → _cW r) (w : Fin (k + 1) → _cW q) :
   _c0 (_ct φ ∘ w)=_ct φ (_c0 w):=by
 ext j
 change ((k+1 : ℝ)⁻¹) * (∑ i,∑ l,(w i).1 l * (φ l).1 j) =
        ∑ l,(((k+1 : ℝ)⁻¹) * ∑ i,(w i).1 l) * (φ l).1 j
 rw [Finset.sum_comm,Finset.mul_sum]
 refine Finset.sum_congr rfl fun l _=>by rw [← Finset.sum_mul,mul_assoc]
private lemma _bu {q k r : ℕ} (φ : Fin (q + 1) → _cW r) (w : Fin (k + 1) → _cW q) :
   _ct (_ct φ ∘ w)=(_ct φ).comp (_ct w):=by
 ext t j
 change (∑ i,t.1 i * ∑ l,(w i).1 l * (φ l).1 j)=∑ l,(∑ i,t.1 i * (w i).1 l) * (φ l).1 j
 simp_rw [Finset.mul_sum,Finset.sum_mul,mul_assoc];exact Finset.sum_comm
private lemma _aw (R : Type) [CommRing R] {q k r : ℕ}
   (φ : Fin (q+1) → _cW r) (v:_cW q) (a:(Fin (k+1) → _cW q) →₀ R) :
   Finsupp.lmapDomain R R (fun u:Fin (k+2) → _cW q=>_ct φ ∘ u) (_cw R v a) =
   _cw R (_ct φ v)
     (Finsupp.lmapDomain R R (fun u:Fin (k+1) → _cW q=>_ct φ ∘ u) a):=by
 have:(Finsupp.lmapDomain R R (fun u:Fin (k+2) → _cW q=>_ct φ ∘ u)).comp (_cw R v) =
     (_cw R (_ct φ v)).comp
       (Finsupp.lmapDomain R R (fun u:Fin (k+1) → _cW q=>_ct φ ∘ u)):=by
   apply _bB;intro u
   simp only [LinearMap.comp_apply,_cw,
     Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
   congr 1;funext i;refine Fin.cases rfl (fun _=>rfl) i
 exact _lCF this a
private lemma _a8 (R : Type) [CommRing R] {q k r : ℕ}
   (φ : Fin (q+1) → _cW r) (a:(Fin (k+2) → _cW q) →₀ R) :
   Finsupp.lmapDomain R R (fun u:Fin (k+1) → _cW q=>_ct φ ∘ u) (_c1 R a) =
   _c1 R (Finsupp.lmapDomain R R (fun u:Fin (k+2) → _cW q=>_ct φ ∘ u) a):=by
 have:(Finsupp.lmapDomain R R (fun u:Fin (k+1) → _cW q=>_ct φ ∘ u)).comp (_c1 R) =
     (_c1 R).comp (Finsupp.lmapDomain R R (fun u:Fin (k+2) → _cW q=>_ct φ ∘ u)):=by
   apply _bB;intro u
   simp only [LinearMap.comp_apply,_c1,
     Finsupp.linearCombination_single,one_smul,map_sum,map_smul,
     Finsupp.lmapDomain_apply,Finsupp.mapDomain_single];rfl
 exact _lCF this a
private lemma _aU (R : Type) [CommRing R] {q r : ℕ} (φ : Fin (q + 1) → _cW r) :
   ∀ (k : ℕ) (a:(Fin (k+1) → _cW q) →₀ R),
     Finsupp.lmapDomain R R (fun u:Fin (k+1) → _cW q=>_ct φ ∘ u) (_cS R k a) =
     _cS R k (Finsupp.lmapDomain R R (fun u:Fin (k+1) → _cW q=>_ct φ ∘ u) a)
 | 0,_=>rfl
 | k+1,a=>by
   have:(Finsupp.lmapDomain R R (fun u:Fin (k+2) → _cW q=>_ct φ ∘ u)).comp (_cS R (k+1)) =
       (_cS R (k+1)).comp (Finsupp.lmapDomain R R (fun u:Fin (k+2) → _cW q=>_ct φ ∘ u)):=by
     apply _bB;intro w
     simp only [LinearMap.comp_apply,_cS,Finsupp.linearCombination_single,one_smul]
     rw [show Finsupp.lmapDomain R R (fun u:Fin (k+2) → _cW q=>_ct φ ∘ u) (Finsupp.single w 1) =
       Finsupp.single (_ct φ ∘ w) 1 by simp [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]]
     rw [_aw,← _bx,_aU R φ k,_a8]
     simp only [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,_cS,
       Finsupp.linearCombination_single,one_smul]
   exact _lCF this a
private lemma _a7 (R : Type) [CommRing R] {q r : ℕ} (φ : Fin (q + 1) → _cW r) :
   ∀ (k : ℕ) (a:(Fin (k+1) → _cW q) →₀ R),
     Finsupp.lmapDomain R R (fun u:Fin (k+2) → _cW q=>_ct φ ∘ u) (_cX R k a) =
     _cX R k (Finsupp.lmapDomain R R (fun u:Fin (k+1) → _cW q=>_ct φ ∘ u) a)
 | 0,_=>by simp [_cX]
 | k+1,a=>by
   have:(Finsupp.lmapDomain R R (fun u:Fin (k+3) → _cW q=>_ct φ ∘ u)).comp (_cX R (k+1)) =
       (_cX R (k+1)).comp (Finsupp.lmapDomain R R (fun u:Fin (k+2) → _cW q=>_ct φ ∘ u)):=by
     apply _bB;intro w
     simp only [LinearMap.comp_apply,_cX,Finsupp.linearCombination_single,one_smul]
     rw [show Finsupp.lmapDomain R R (fun u:Fin (k+2) → _cW q=>_ct φ ∘ u) (Finsupp.single w 1) =
       Finsupp.single (_ct φ ∘ w) 1 by simp [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]]
     rw [_aw,← _bx,map_sub,map_sub,
       map_sub (Finsupp.lmapDomain R R (fun u:Fin (k+1+1) → _cW q=>_ct φ ∘ u)),
       show Finsupp.lmapDomain R R (fun u:Fin (k+1+1) → _cW q=>_ct φ ∘ u) (_cS R (k+1) (Finsupp.single w 1)) =
         _cS R (k+1) (Finsupp.lmapDomain R R (fun u:Fin (k+1+1) → _cW q=>_ct φ ∘ u) (Finsupp.single w 1)) from
         _aU R φ (k+1) _,
       _a7 R φ k,_a8]
     simp only [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,_cX,
       Finsupp.linearCombination_single,one_smul,map_sub]
   exact _lCF this a
private lemma _bP (R : Type) [CommRing R] {q k r : ℕ} (φ : Fin (q + 1) → _cW r)
   (a:(Fin (k+1) → _cW q) →₀ R) :
   (SingCpx.map R (_ct φ)).f k (_cx R a) =
   _cx R (Finsupp.lmapDomain R R (fun w:Fin (k+1) → _cW q=>_ct φ ∘ w) a):=by
 have:((SingCpx.map R (_ct φ)).f k).comp (_cx R) =
     (_cx R).comp (Finsupp.lmapDomain R R (fun w:Fin (k+1) → _cW q=>_ct φ ∘ w)):=by
   apply _bB;intro w
   simp only [LinearMap.comp_apply,SingCpx.map,_cx,
     Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,Sing.map,_bu]
 exact _lCF this a
private lemma _Z {p q : ℕ} (w : Fin (p + 1) → _cW q) :
   _ct w ∘ _cz p=w:=by
 funext i;ext j
 change (∑ k:Fin (p+1),Pi.single (M:=fun _ => ℝ) i 1 k * (w k).1 j)=(w i).1 j
 simp [Pi.single_apply]
noncomputable def _cT (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] :
   Cpx.Hom (SingCpx R X) (SingCpx R X) where
 f p:=Finsupp.linearCombination R fun σ : Sing p X =>
   (SingCpx.map R σ).f p (_cx R (_cS R p (Finsupp.single (_cz p) 1)))
 comm p x:=by
   have:(Finsupp.linearCombination R fun τ : Sing p X =>
       (SingCpx.map R τ).f p (_cx R (_cS R p (Finsupp.single (_cz p) 1)))).comp
         (_cU R X p) =
     (_cU R X p).comp (Finsupp.linearCombination R fun σ : Sing (p+1) X =>
       (SingCpx.map R σ).f (p+1) (_cx R (_cS R (p+1) (Finsupp.single (_cz (p+1)) 1)))):=by
     apply _bB;intro σ
     simp only [LinearMap.comp_apply,_bF,
       Finsupp.linearCombination_single,one_smul,map_sum,map_smul]
     rw [← (SingCpx.map R σ).comm p,← _bA,_b2 R p]
     simp only [_c1,Finsupp.linearCombination_single,one_smul,map_sum,map_smul]
     refine Finset.sum_congr rfl fun i _ => ?_
     congr 1
     have hfa:_ct (_cz (p+1) ∘ i.succAbove)=_cn p i:=by
       rw [← _bv,_aQ];rfl
     have hn:(SingCpx.map R (_ct (_cz (p+1) ∘ i.succAbove))).f p
           (_cx R (_cS R p (Finsupp.single (_cz p) 1))) =
         _cx R (_cS R p (Finsupp.single (_ct (_cz (p+1) ∘ i.succAbove) ∘ _cz p) 1)):=by
       rw [_bP,_aU];simp [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
     rw [_Z] at hn
     rw [← hn,hfa]
     change (SingCpx.map R (σ.comp (_cn p i))).f p _=_
     rw [SingCpx.map_comp];rfl
   exact _lCF this x
noncomputable def _cY (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] :
   Cpx.Homotopy (Cpx.Hom.id (SingCpx R X)) (_cT R X) where
 s p:=Finsupp.linearCombination R fun σ : Sing p X =>
   (SingCpx.map R σ).f (p+1) (_cx R (_cX R p (Finsupp.single (_cz p) 1)))
 zero x:=by
   have:(_cU R X 0).comp (Finsupp.linearCombination R fun σ : Sing 0 X =>
     (SingCpx.map R σ).f 1 (_cx R (_cX R 0 (Finsupp.single (_cz 0) 1)))) =
     (Cpx.Hom.id (SingCpx R X)).f 0 - (_cT R X).f 0:=by
     apply _bB;intro σ
     simp [_cX,_cT,_cS,_aQ,SingCpx.map,Cpx.Hom.id,Finsupp.lmapDomain_apply,
       Finsupp.mapDomain_single,_cx,Sing.map]
   exact _lCF this x
 succ p x:=by
   have:(_cU R X (p+1)).comp (Finsupp.linearCombination R fun σ : Sing (p+1) X =>
         (SingCpx.map R σ).f (p+2) (_cx R (_cX R (p+1) (Finsupp.single (_cz (p+1)) 1)))) +
       (Finsupp.linearCombination R fun τ : Sing p X =>
         (SingCpx.map R τ).f (p+1) (_cx R (_cX R p (Finsupp.single (_cz p) 1)))).comp
         (_cU R X p) =
     (Cpx.Hom.id (SingCpx R X)).f (p+1) - (_cT R X).f (p+1):=by
     apply _bB;intro σ
     simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,
       LinearMap.id_apply,Finsupp.linearCombination_single,one_smul,
       _bF,map_sum,map_smul,_cT]
     rw [← (SingCpx.map R σ).comm (p+1),← _bA]
     have hTface:(∑ i:Fin (p+2),(-1:R) ^ i.val •
         (SingCpx.map R (σ.face i)).f (p+1) (_cx R (_cX R p (Finsupp.single (_cz p) 1)))) =
       (SingCpx.map R σ).f (p+1) (_cx R (_cX R p (_c1 R (Finsupp.single (_cz (p+1)) 1)))):=by
       simp only [_c1,Finsupp.linearCombination_single,one_smul,map_sum,map_smul]
       refine Finset.sum_congr rfl fun i _ => ?_
       congr 1
       have hfa:_ct (_cz (p+1) ∘ i.succAbove)=_cn p i:=by
         rw [← _bv,_aQ];rfl
       have hn:(SingCpx.map R (_ct (_cz (p+1) ∘ i.succAbove))).f (p+1)
             (_cx R (_cX R p (Finsupp.single (_cz p) 1))) =
           _cx R (_cX R p (Finsupp.single (_ct (_cz (p+1) ∘ i.succAbove) ∘ _cz p) 1)):=by
         rw [_bP,_a7];simp [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
       rw [_Z] at hn
       rw [← hn,hfa]
       change (SingCpx.map R (σ.comp (_cn p i))).f (p+1) _=_
       rw [SingCpx.map_comp];rfl
     rw [hTface,← map_add,← map_add,_a4 R p,map_sub,map_sub]
     simp [_cx,_aQ,SingCpx.map,Cpx.Hom.id,Finsupp.lmapDomain_apply,
       Finsupp.mapDomain_single,Sing.map]
   exact _lCF this x
lemma _aZ (R : Type) [CommRing R] {X ι : Type} [TopologicalSpace X]
   (𝒰 : ι → Set X) (p : ℕ) {c : Sing p X →₀ R}
   (hc:c ∈ _cq R 𝒰 p) :
   (_cT R X).f p c ∈ _cq R 𝒰 p:=by
 classical
 change ((_cT R X).f p:(Sing p X →₀ R) →ₗ[R] (Sing p X →₀ R)) c ∈ _cq R 𝒰 p
 rw [← Finsupp.sum_single c,Finsupp.sum,map_sum]
 refine Submodule.sum_mem _ fun σ hσ => ?_
 have hsm:Finsupp.single σ (c σ)=c σ • Finsupp.single σ (1:R):=by
   rw [Finsupp.smul_single,smul_eq_mul,mul_one]
 rw [hsm,map_smul];refine Submodule.smul_mem _ _ ?_
 obtain ⟨i,hi⟩:=hc σ (_fMS hσ)
 intro τ hτ
 have hτs : τ ∈ ((_cT R X).f p (Finsupp.single σ 1)).support:=Finsupp.mem_support_iff.mpr hτ
 simp only [_cT,Finsupp.linearCombination_single,one_smul,SingCpx.map,
   Finsupp.lmapDomain_apply] at hτs
 rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτs) with ⟨τ',_,rfl⟩
 exact ⟨i,by rintro _ ⟨t,rfl⟩;exact hi ⟨τ' t,rfl⟩⟩
lemma _a1 (R : Type) [CommRing R] {X ι : Type} [TopologicalSpace X]
   (𝒰 : ι → Set X) (p : ℕ) {c : Sing p X →₀ R}
   (hc:c ∈ _cq R 𝒰 p) :
   (_cY R X).s p c ∈ _cq R 𝒰 (p+1):=by
 classical
 change ((_cY R X).s p:(Sing p X →₀ R) →ₗ[R] (Sing (p+1) X →₀ R)) c ∈ _cq R 𝒰 (p+1)
 rw [← Finsupp.sum_single c,Finsupp.sum,map_sum]
 refine Submodule.sum_mem _ fun σ hσ => ?_
 have hsm:Finsupp.single σ (c σ)=c σ • Finsupp.single σ (1:R):=by
   rw [Finsupp.smul_single,smul_eq_mul,mul_one]
 rw [hsm,map_smul];refine Submodule.smul_mem _ _ ?_
 obtain ⟨i,hi⟩:=hc σ (_fMS hσ)
 intro τ hτ
 have hτs : τ ∈ ((_cY R X).s p (Finsupp.single σ 1)).support:=Finsupp.mem_support_iff.mpr hτ
 simp only [_cY,Finsupp.linearCombination_single,one_smul,SingCpx.map,
   Finsupp.lmapDomain_apply] at hτs
 rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτs) with ⟨τ',_,rfl⟩
 exact ⟨i,by rintro _ ⟨t,rfl⟩;exact hi ⟨τ' t,rfl⟩⟩
noncomputable def _cK (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] :
   ℕ → Cpx.Hom (SingCpx R X) (SingCpx R X)
 | 0=>Cpx.Hom.id _
 | m+1=>Cpx.Hom.comp (_cT R X) (_cK R X m)
lemma _I (R : Type) [CommRing R] {X ι : Type} [TopologicalSpace X]
   (𝒰 : ι → Set X) (m p : ℕ) {c : Sing p X →₀ R}
   (hc:c ∈ _cq R 𝒰 p) :
   (_cK R X m).f p c ∈ _cq R 𝒰 p:=by
 induction m with
 | zero=>exact hc
 | succ m ih=>exact _aZ R 𝒰 p ih
lemma _ac (R : Type) [CommRing R] {X ι : Type} [TopologicalSpace X]
   (𝒰 : ι → Set X) (hopen:∀ i,IsOpen (𝒰 i)) (hcov:∀ x:X,∃ i,x ∈ 𝒰 i)
   (p : ℕ) (σ : Sing p X) :
   ∃ m : ℕ,(_cK R X m).f p (Finsupp.single σ 1) ∈ _cq R 𝒰 p:=by
 classical
 obtain ⟨δ,hδ,hleb⟩:=lebesgue_number_lemma_of_metric (isCompact_univ (X:=_cW p))
   (fun i=>(hopen i).preimage σ.continuous)
   (fun t _=>let ⟨i,hi⟩:=hcov (σ t);Set.mem_iUnion.mpr ⟨i,hi⟩)
 have hlt1:(p : ℝ) / (p+1 : ℝ) < 1:=by
   rw [div_lt_one (by positivity)];linarith
 have hnn:0 ≤ (p : ℝ) / (p+1 : ℝ):=div_nonneg (by positivity) (by positivity)
 obtain ⟨m,hm⟩:=exists_pow_lt_of_lt_one hδ hlt1
 refine ⟨m,?_⟩
 have hiter_eq:∀ (k : ℕ) (c:(Fin (p+1) → _cW p) →₀ R),
     (_cK R X k).f p ((SingCpx.map R σ).f p (_cx R c)) =
     (SingCpx.map R σ).f p (_cx R (_cf R k c)):=by
   intro k;induction k with
   | zero=>intro c;rfl
   | succ k ih =>
     intro c
     change (_cT R X).f p ((_cK R X k).f p ((SingCpx.map R σ).f p (_cx R c))) =
            (SingCpx.map R σ).f p (_cx R (_cS R p (_cf R k c)))
     rw [ih c]
     have:((_cT R X).f p).comp (((SingCpx.map R σ).f p).comp (_cx R)) =
         ((SingCpx.map R σ).f p).comp ((_cx R).comp (_cS R p)):=by
       apply _bB;intro w
       simp only [LinearMap.comp_apply,SingCpx.map,_cx,
         Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,_cT,
         Finsupp.linearCombination_single,one_smul,Sing.map]
       have hcomp:Finsupp.mapDomain (Sing.map (σ.comp (_ct w)))
             (Finsupp.mapDomain _ct (_cS R p (Finsupp.single (_cz p) 1))) =
           Finsupp.mapDomain (Sing.map σ) (Finsupp.mapDomain (Sing.map (_ct w))
             (Finsupp.mapDomain _ct (_cS R p (Finsupp.single (_cz p) 1)))):=by
         rw [← Finsupp.mapDomain_comp,← Finsupp.mapDomain_comp,← Finsupp.mapDomain_comp];rfl
       rw [hcomp]
       congr 1
       have hm:=_bP R w (_cS R p (Finsupp.single (_cz p) 1))
       simp only [SingCpx.map,_cx,Finsupp.lmapDomain_apply] at hm
       rw [hm]
       congr 1
       have hsd:=_aU R w p (Finsupp.single (_cz p) 1)
       simp only [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,_Z] at hsd
       exact hsd
     exact _lCF this (_cf R k c)
 have h1:=hiter_eq m (Finsupp.single (_cz p) 1)
 have hlhs:(SingCpx.map R σ).f p (_cx R (Finsupp.single (_cz p) 1))=Finsupp.single σ 1:=by
   simp [_cx,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,_aQ,
     SingCpx.map,Sing.map]
 rw [hlhs] at h1
 intro τ hτ
 have hτs : τ ∈ ((_cK R X m).f p (Finsupp.single σ 1)).support:=Finsupp.mem_support_iff.mpr hτ
 rw [h1] at hτs
 simp only [SingCpx.map,_cx,Finsupp.lmapDomain_apply] at hτs
 rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτs) with ⟨τ',hτ',rfl⟩
 rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτ') with ⟨u,hu,rfl⟩
 have hdiam_u:_cV u < δ := by
   calc _cV u ≤ (((p : ℝ) / (p+1 : ℝ)) ^ m) * _cV (_cz p) :=
         _V R m (_cz p) u hu
     _ ≤ (((p : ℝ) / (p+1 : ℝ)) ^ m) * 1:=by
         refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hnn m)
         refine Finset.sup'_le _ _ fun ⟨a,b⟩ _ => ?_
         refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
         change |Pi.single (M:=fun _ => ℝ) a 1 k - Pi.single (M:=fun _ => ℝ) b 1 k| ≤ 1
         simp only [Pi.single_apply]
         split_ifs <;> norm_num
     _ < δ := by linarith
 let t0:_cW p:=⟨Pi.single 0 1,single_mem_stdSimplex ℝ 0⟩
 obtain ⟨i,hi⟩:=hleb (_ct u t0) (Set.mem_univ _)
 exact ⟨i,by
   rintro _ ⟨t,rfl⟩
   exact hi (Metric.mem_ball.mpr (lt_of_le_of_lt (_T u t t0) hdiam_u))⟩
noncomputable def _cL (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] (m : ℕ) (p : ℕ) :
   (Sing p X →₀ R) →ₗ[R] (Sing (p+1) X →₀ R) :=
 ∑ r ∈ Finset.range m,((_cY R X).s p).comp ((_cK R X r).f p)
lemma _bd (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] (m : ℕ)
   (x:Sing 0 X →₀ R) :
   _cU R X 0 (_cL R X m 0 x)=x - (_cK R X m).f 0 x:=by
 induction m with
 | zero=>simp [_cL,_cK,Cpx.Hom.id]
 | succ m ih =>
   have hstep:_cL R X (m+1) 0 x=_cL R X m 0 x+(_cY R X).s 0 ((_cK R X m).f 0 x):=by
     simp [_cL,Finset.sum_range_succ]
   have htc:_cU R X 0 ((_cY R X).s 0 ((_cK R X m).f 0 x)) =
       (_cK R X m).f 0 x - (_cT R X).f 0 ((_cK R X m).f 0 x) :=
     (_cY R X).zero ((_cK R X m).f 0 x)
   rw [hstep,map_add,ih,htc]
   change x - (_cK R X m).f 0 x+((_cK R X m).f 0 x - (_cT R X).f 0 ((_cK R X m).f 0 x)) =
          x - (_cT R X).f 0 ((_cK R X m).f 0 x)
   abel
lemma _bc (R:Type) [CommRing R] (X:Type) [TopologicalSpace X] (m p : ℕ)
   (x:Sing (p+1) X →₀ R) :
   _cU R X (p+1) (_cL R X m (p+1) x)+_cL R X m p (_cU R X p x) =
   x - (_cK R X m).f (p+1) x:=by
 induction m with
 | zero=>simp [_cL,_cK,Cpx.Hom.id]
 | succ m ih =>
   have hstep1:_cL R X (m+1) (p+1) x =
       _cL R X m (p+1) x+(_cY R X).s (p+1) ((_cK R X m).f (p+1) x):=by
     simp [_cL,Finset.sum_range_succ]
   have hstep2:_cL R X (m+1) p (_cU R X p x) =
       _cL R X m p (_cU R X p x)+(_cY R X).s p ((_cK R X m).f p (_cU R X p x)):=by
     simp [_cL,Finset.sum_range_succ]
   rw [hstep1,hstep2,map_add,(_cK R X m).comm p x]
   have htc:_cU R X (p+1) ((_cY R X).s (p+1) ((_cK R X m).f (p+1) x)) +
       (_cY R X).s p (_cU R X p ((_cK R X m).f (p+1) x)) =
       (_cK R X m).f (p+1) x - (_cT R X).f (p+1) ((_cK R X m).f (p+1) x) :=
     (_cY R X).succ p ((_cK R X m).f (p+1) x)
   calc _cU R X (p+1) (_cL R X m (p+1) x) +
         _cU R X (p+1) ((_cY R X).s (p+1) ((_cK R X m).f (p+1) x)) +
         (_cL R X m p (_cU R X p x)+(_cY R X).s p (_cU R X p ((_cK R X m).f (p+1) x)))
       = (_cU R X (p+1) (_cL R X m (p+1) x)+_cL R X m p (_cU R X p x)) +
         (_cU R X (p+1) ((_cY R X).s (p+1) ((_cK R X m).f (p+1) x)) +
           (_cY R X).s p (_cU R X p ((_cK R X m).f (p+1) x))):=by abel
     _=(x - (_cK R X m).f (p+1) x) +
         ((_cK R X m).f (p+1) x - (_cT R X).f (p+1) ((_cK R X m).f (p+1) x)):=by
           rw [ih,htc]
     _=x - (_cK R X (m+1)).f (p+1) x:=by
           change _=x - (_cT R X).f (p+1) ((_cK R X m).f (p+1) x);abel
theorem _v (R : Type) [CommRing R] {X ι : Type} [TopologicalSpace X]
   (𝒰 𝒱 : ι → Set X) (hopen:∀ i,IsOpen (𝒰 i)) (hcov:∀ x:X,∃ i,x ∈ 𝒰 i)
   (hle:∀ i,𝒰 i ⊆ 𝒱 i) :
   Cpx.QuasiIso (_bQ R 𝒱).incl:=by
 classical
 have hmOf_def : ∀ (p : ℕ), {m : Sing p X → ℕ // True} := fun _ => ⟨fun _ => 0, trivial⟩
 let mOf:(p : ℕ) → Sing p X → ℕ :=
   Nat.rec
     (fun σ => Nat.find (_ac R 𝒰 hopen hcov 0 σ))
     (fun p prev σ =>
       max (Nat.find (_ac R 𝒰 hopen hcov (p+1) σ))
         (Finset.univ.sup fun i:Fin (p+2)=>prev (σ.face i)))
 have hU_le_V:∀ p,_cq R 𝒰 p ≤ _cq R 𝒱 p:=fun p c hc σ hσ =>
   let ⟨i,hi⟩:=hc σ hσ;⟨i,le_trans hi (hle i)⟩
 have hmOf_spec:∀ p σ,(_cK R X (mOf p σ)).f p (Finsupp.single σ 1) ∈ _cq R 𝒰 p:=by
   intro p σ
   have hle':Nat.find (_ac R 𝒰 hopen hcov p σ) ≤ mOf p σ := by
     cases p with | zero=>exact le_rfl | succ k=>exact le_max_left _ _
   set k:=Nat.find (_ac R 𝒰 hopen hcov p σ)
   have hk:(_cK R X k).f p (Finsupp.single σ 1) ∈ _cq R 𝒰 p :=
     Nat.find_spec (_ac R 𝒰 hopen hcov p σ)
   have hsplit:∀ d,(_cK R X (k+d)).f p (Finsupp.single σ 1) ∈ _cq R 𝒰 p:=by
     intro d;induction d with | zero=>exact hk | succ d ih=>exact _aZ R 𝒰 p ih
   simpa [Nat.add_sub_of_le hle'] using hsplit (mOf p σ - k)
 have hmOf_face_le:∀ p (σ : Sing (p+1) X) (i:Fin (p+2)),
     mOf p (σ.face i) ≤ mOf (p+1) σ := fun p σ i=>by
   change mOf p (σ.face i) ≤ max (Nat.find (_ac R 𝒰 hopen hcov (p+1) σ))
     (Finset.univ.sup fun j:Fin (p+2)=>mOf p (σ.face j))
   exact le_trans (Finset.le_sup (f:=fun j:Fin (p+2)=>mOf p (σ.face j)) (Finset.mem_univ i))
     (le_max_right _ _)
 let D (p : ℕ):(Sing p X →₀ R) →ₗ[R] (Sing (p+1) X →₀ R) :=
   Finsupp.linearCombination R fun σ : Sing p X=>_cL R X (mOf p σ) p (Finsupp.single σ 1)
 have hD_V : ∀ p {c}, c ∈ _cq R 𝒱 p → D p c ∈ _cq R 𝒱 (p + 1) := by
   intro p c hc
   rw [← Finsupp.sum_single c,Finsupp.sum,map_sum]
   refine Submodule.sum_mem _ fun σ hσ => ?_
   have hsm:Finsupp.single σ (c σ)=c σ • Finsupp.single σ (1:R):=by
     rw [Finsupp.smul_single,smul_eq_mul,mul_one]
   rw [hsm,map_smul]
   refine Submodule.smul_mem _ _ ?_
   simp only [D,Finsupp.linearCombination_single,one_smul,_cL,LinearMap.sum_apply,
     LinearMap.comp_apply]
   refine Submodule.sum_mem _ fun r _ => ?_
   apply _a1 R 𝒱 p
   apply _I R 𝒱 r p
   exact fun τ hτ => by
     have hτσ : τ = σ := by by_contra h;simp [h] at hτ
     rw [hτσ];exact hc σ (Finsupp.mem_support_iff.mp hσ)
 let ρ_fun (p : ℕ):(Sing p X →₀ R) →ₗ[R] (Sing p X →₀ R) :=
   match p with
   | 0=>LinearMap.id - (_cU R X 0).comp (D 0)
   | p+1=>LinearMap.id - (_cU R X (p+1)).comp (D (p+1)) - (D p).comp (_cU R X p)
 have hρ_comm:∀ p x,ρ_fun p (_cU R X p x)=_cU R X p (ρ_fun (p+1) x):=by
   intro p x;cases p with
   | zero =>
     simp only [ρ_fun,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,map_sub]
     rw [show _cU R X 0 (_cU R X (0+1) (D (0+1) x))=0 from LinearMap.congr_fun (_aN R X 0) (D 1 x),sub_zero]
   | succ k =>
     simp only [ρ_fun,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,map_sub]
     rw [show _cU R X k (_cU R X (k+1) x)=0 from LinearMap.congr_fun (_aN R X k) x,
         show _cU R X (k+1) (_cU R X (k+2) (D (k+2) x))=0 from _lCF (_aN R X (k+1)) (D (k+2) x),
         map_zero,sub_zero,sub_zero]
 have hDIter_diff_small:∀ (p k m : ℕ) (σ : Sing p X),k ≤ m →
     (_cK R X k).f p (Finsupp.single σ 1) ∈ _cq R 𝒰 p →
     _cL R X m p (Finsupp.single σ 1) - _cL R X k p (Finsupp.single σ 1) ∈ _cq R 𝒰 (p+1):=by
   intro p k m σ hkm hk
   have hsplit:∀ d,_cL R X (k+d) p (Finsupp.single σ 1) -
       _cL R X k p (Finsupp.single σ 1) ∈ _cq R 𝒰 (p+1):=by
     intro d;induction d with
     | zero=>simp
     | succ d ih =>
       have hstep:_cL R X (k+(d+1)) p (Finsupp.single σ 1) =
           _cL R X (k+d) p (Finsupp.single σ 1) +
           (_cY R X).s p ((_cK R X (k+d)).f p (Finsupp.single σ 1)):=by
         dsimp [_cL];rw [show k+(d+1)=(k+d)+1 by omega,Finset.sum_range_succ];rfl
       rw [hstep,add_sub_right_comm]
       refine _sAM _ ih (_a1 R 𝒰 p ?_)
       have:∀ e,(_cK R X (k+e)).f p (Finsupp.single σ 1) ∈ _cq R 𝒰 p:=by
         intro e;induction e with | zero=>exact hk | succ e ihe=>exact _aZ R 𝒰 p ihe
       exact this d
   simpa [Nat.add_sub_of_le hkm] using hsplit (m - k)
 have hρ_mem:∀ p c,ρ_fun p c ∈ _cq R 𝒱 p:=fun p c=>by
   apply hU_le_V p
   rw [← Finsupp.sum_single c,Finsupp.sum,map_sum]
   refine Submodule.sum_mem _ fun σ _ => ?_
   have hsm:Finsupp.single σ (c σ)=c σ • Finsupp.single σ (1:R):=by
     rw [Finsupp.smul_single,smul_eq_mul,mul_one]
   rw [hsm,map_smul];refine Submodule.smul_mem _ _ ?_
   cases p with
   | zero =>
     simp only [ρ_fun,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
       D,Finsupp.linearCombination_single,one_smul]
     rw [_bd,sub_sub_cancel];exact hmOf_spec 0 σ
   | succ k =>
     set m:=mOf (k+1) σ
     have h1 : ρ_fun (k+1) (Finsupp.single σ 1) =
         (_cK R X m).f (k+1) (Finsupp.single σ 1) +
         (_cL R X m k (_cU R X k (Finsupp.single σ 1)) -
           D k (_cU R X k (Finsupp.single σ 1))):=by
       simp only [ρ_fun,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply]
       have hDσ : D (k+1) (Finsupp.single σ 1)=_cL R X m (k+1) (Finsupp.single σ 1):=by
         simp [D,m]
       rw [hDσ]
       have hiter:=_bc R X m k (Finsupp.single σ 1)
       change _cU R X (k+1) _+_cL R X m k (_cU R X k _)=_ at hiter
       have hsub:Finsupp.single σ 1 - _cU R X (k+1) (_cL R X m (k+1) (Finsupp.single σ 1)) =
           (_cK R X m).f (k+1) (Finsupp.single σ 1) +
           _cL R X m k (_cU R X k (Finsupp.single σ 1)):=by
         calc _=(_cU R X (k+1) (_cL R X m (k+1) (Finsupp.single σ 1)) +
                   _cL R X m k (_cU R X k (Finsupp.single σ 1)) +
                   (_cK R X m).f (k+1) (Finsupp.single σ 1)) -
                   _cU R X (k+1) (_cL R X m (k+1) (Finsupp.single σ 1)):=by rw [hiter];abel
           _=_:=by abel
       rw [hsub];abel
     rw [h1]
     refine _sAM _ (hmOf_spec (k+1) σ) ?_
     rw [_bF,map_sum,map_sum,← Finset.sum_sub_distrib]
     refine Submodule.sum_mem _ fun i _ => ?_
     rw [map_smul,map_smul,← smul_sub]
     refine Submodule.smul_mem _ _ ?_
     have hDi:D k (Finsupp.single (σ.face i) 1) =
         _cL R X (mOf k (σ.face i)) k (Finsupp.single (σ.face i) 1):=by simp [D]
     rw [hDi]
     exact hDIter_diff_small k (mOf k (σ.face i)) m (σ.face i)
       (hmOf_face_le k σ i) (hmOf_spec k (σ.face i))
 let ρ : Cpx.Hom (SingCpx R X) (_bQ R 𝒱).toCpx :=
   { f := fun p => (ρ_fun p).codRestrict (_cq R 𝒱 p) (hρ_mem p)
     comm:=fun p x=>Subtype.ext (hρ_comm p x) }
 let e:Cpx.HomotopyEquiv (_bQ R 𝒱).toCpx (SingCpx R X) :=
   { toFun := (_bQ R 𝒱).incl
     invFun := ρ
     left_inv := {
       s:=fun p=>(-(D p).comp (_cq R 𝒱 p).subtype).codRestrict (_cq R 𝒱 (p+1))
         (fun x=>Submodule.neg_mem _ (hD_V p x.2))
       zero:=fun x=>Subtype.ext (by
         change _cU R X 0 (-D 0 x.1) = ρ_fun 0 x.1 - x.1
         simp only [ρ_fun,map_neg,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply]
         abel)
       succ:=fun p x=>Subtype.ext (by
         change _cU R X (p+1) (-D (p+1) x.1)+(-D p (_cU R X p x.1)) = ρ_fun (p+1) x.1 - x.1
         simp only [ρ_fun,map_neg,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply]
         abel) }
     right_inv := {
       s:=fun p => -D p
       zero:=fun x=>by
         change _cU R X 0 (-D 0 x) = ρ_fun 0 x - x
         simp only [ρ_fun,map_neg,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply]
         abel
       succ:=fun p x=>by
         change _cU R X (p+1) (-D (p+1) x)+(-D p (_cU R X p x)) = ρ_fun (p+1) x - x
         simp only [ρ_fun,map_neg,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply]
         abel } }
 exact e.quasiIso
lemma _4 (R : Type) [CommRing R] {X ι : Type} [TopologicalSpace X]
   (𝒰 : ι → Set X) (hopen:∀ i,IsOpen (𝒰 i)) (hcov:∀ x:X,∃ i,x ∈ 𝒰 i) :
   Cpx.QuasiIso (_bQ R 𝒰).incl :=
 _v R 𝒰 𝒰 hopen hcov (fun _=>le_rfl)
lemma Cpx.SES.five_lemma_hom {k : Type} [Field k]
   {A B C A' B' C' : Cpx k} (S : Cpx.SES A B C) (S' : Cpx.SES A' B' C')
   (fA:Cpx.Hom A A') (fB:Cpx.Hom B B') (fC:Cpx.Hom C C')
   (hi:∀ n x,fB.f n (S.i.f n x)=S'.i.f n (fA.f n x))
   (hp:∀ n x,fC.f n (S.p.f n x)=S'.p.f n (fB.f n x))
   (hA:Cpx.QuasiIso fA) (hB:Cpx.QuasiIso fB) :
   Cpx.QuasiIso fC:=by
 intro n
 cases n with
 | zero =>
   exact Cpx.five_lemma
     (S.i.mapH 0) (S.p.mapH 0) (0:C.H 0 →ₗ[k] PUnit) (0:PUnit →ₗ[k] PUnit)
     (S'.i.mapH 0) (S'.p.mapH 0) (0:C'.H 0 →ₗ[k] PUnit) (0:PUnit →ₗ[k] PUnit)
     (fA.mapH 0) (fB.mapH 0) (fC.mapH 0) (LinearMap.id) (LinearMap.id)
     (S.exact_B 0)
     (by rw [LinearMap.range_eq_top.mpr S.p_mapH_zero_surj,LinearMap.ker_zero])
     (by ext x;simp)
     (S'.exact_B 0)
     (by rw [LinearMap.range_eq_top.mpr S'.p_mapH_zero_surj,LinearMap.ker_zero])
     (by ext x;simp)
     (fun x=>by induction x using Cpx.H_ind with | h a ha=>simp [hi])
     (fun x=>by induction x using Cpx.H_ind with | h b hb=>simp [hp])
     (fun _=>rfl) (fun _=>rfl)
     (hA 0).2 (hB 0) Function.bijective_id Function.injective_id
 | succ m =>
   exact Cpx.five_lemma
     (S.i.mapH (m+1)) (S.p.mapH (m+1)) (S.delta m) (S.i.mapH m)
     (S'.i.mapH (m+1)) (S'.p.mapH (m+1)) (S'.delta m) (S'.i.mapH m)
     (fA.mapH (m+1)) (fB.mapH (m+1)) (fC.mapH (m+1)) (fA.mapH m) (fB.mapH m)
     (S.exact_B (m+1)) (S.exact_C m) (S.exact_A m)
     (S'.exact_B (m+1)) (S'.exact_C m) (S'.exact_A m)
     (fun x=>by induction x using Cpx.H_ind with | h a ha=>simp [hi])
     (fun x=>by induction x using Cpx.H_ind with | h b hb=>simp [hp])
     (fun x=>_lCF (S.delta_nat S' fA fB fC hi hp m) x)
     (fun x=>by induction x using Cpx.H_ind with | h a ha=>simp [hi])
     (hA (m+1)).2 (hB (m+1)) (hA m) (hB m).1
theorem _ai {k : Type} [Field k] {X : Type} [TopologicalSpace X]
   (A B:Set X) (hcov:∀ x:X,x ∈ interior A ∨ x ∈ interior B) (n : ℕ) :
   Function.Bijective (RelH.map k n (_bR B)
     (A := {x : B | (x : X) ∈ A}) (B := A) (fun _ hx => hx)) := by
 let 𝒰 : Bool → Set X:=fun b=>if b then interior A else interior B
 let 𝒱 : Bool → Set X:=fun b=>if b then A else B
 have hq:Cpx.QuasiIso (_bQ k 𝒱).incl :=
   _v k 𝒰 𝒱 (fun b=>by cases b <;> exact isOpen_interior)
     (fun x=>by rcases hcov x with h | h;exact ⟨true,h⟩;exact ⟨false,h⟩)
     (fun b=>by cases b <;> exact interior_subset)
 let A_in_V:Cpx.SubCpx (_bQ k 𝒱).toCpx :=
   { sub := fun p => (_ch k A p).comap (_cq k 𝒱 p).subtype
     d_mem:=fun p x hx=>(_bI k A).d_mem p hx }
 let fA:Cpx.Hom A_in_V.toCpx (_bI k A).toCpx :=
   { f := fun p =>
       { toFun := fun x => ⟨x.1.1, x.2⟩
         map_add':=fun _ _=>rfl
         map_smul':=fun _ _=>rfl }
     comm:=fun _ _=>rfl }
 have hfA_q:Cpx.QuasiIso fA:=fun m=>by
   have hbij:∀ p,Function.Bijective (fA.f p):=fun p =>
     ⟨fun x y h=>Subtype.ext (Subtype.ext (congrArg (fun z:_ch k A p=>z.1) h)),
      fun ⟨c,hc⟩=>⟨⟨⟨c,fun σ hσ => ⟨true,hc σ hσ⟩⟩,hc⟩,Subtype.ext rfl⟩⟩
   exact (LinearEquiv.ofBijective (fA.mapH m) (by
     constructor
     · intro a b hab;induction a using Cpx.H_ind with | h x hx =>
       induction b using Cpx.H_ind with | h y hy =>
       rw [Cpx.Hom.mapH_mkH,Cpx.Hom.mapH_mkH,Cpx.mkH_eq_mkH_iff] at hab
       rw [Cpx.mkH_eq_mkH_iff]
       rcases hab with ⟨w,hw⟩
       exact ⟨(hbij (m+1)).2 w |>.choose,(hbij m).1 (by
         change (fA.f m) ((A_in_V.toCpx.d m) _)=(fA.f m) (x - y)
         rw [fA.comm m,((hbij (m+1)).2 w).choose_spec,hw];rfl)⟩
     · intro c;induction c using Cpx.H_ind with | h x hx =>
       rcases (hbij m).2 x with ⟨y,hy⟩
       have hyZ:y ∈ A_in_V.toCpx.Z m:=by
         cases m with
         | zero=>trivial
         | succ r=>exact (hbij r).1 (by rw [fA.comm r,hy,hx,map_zero])
       exact ⟨A_in_V.toCpx.mkH m y hyZ,by rw [Cpx.Hom.mapH_mkH];congr 1⟩)).bijective
 let fC:Cpx.Hom A_in_V.quotCpx (RelCpx k X A) :=
   { f := fun p => Submodule.mapQ _ _ (_cq k 𝒱 p).subtype (fun _ hx => hx)
     comm:=fun p x=>by refine Quotient.inductionOn' x fun c=>rfl }
 have hfC_q:Cpx.QuasiIso fC :=
   Cpx.SES.five_lemma_hom A_in_V.ses (_bI k A).ses fA (_bQ k 𝒱).incl fC
     (fun _ _=>rfl) (fun _ _=>rfl) hfA_q hq
 let g : Cpx.Hom (RelCpx k B {x : B | (x : X) ∈ A}) A_in_V.quotCpx :=
   { f := fun p => Submodule.mapQ _ _
       ((Finsupp.lmapDomain k k (Sing.map (_bR B))).codRestrict (_cq k 𝒱 p) (fun c τ hτ => by
         classical
         have hτs : τ ∈ (Finsupp.mapDomain (Sing.map (_bR B)) c).support :=
           Finsupp.mem_support_iff.mpr hτ
         rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτs) with ⟨σ,_,rfl⟩
         exact ⟨false,by rintro _ ⟨t,rfl⟩;exact (σ t).2⟩))
       (fun c hc τ hτ => by
         classical
         have hτs : τ ∈ (Finsupp.mapDomain (Sing.map (_bR B)) c).support :=
           Finsupp.mem_support_iff.mpr hτ
         rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτs) with ⟨σ,hσ,rfl⟩
         rintro _ ⟨t,rfl⟩;exact hc σ (_fMS hσ) ⟨t,rfl⟩)
     comm:=fun p x=>by
       refine Quotient.inductionOn' x fun c => ?_
       exact congrArg (Submodule.Quotient.mk (p:=A_in_V.sub p))
         (Subtype.ext ((SingCpx.map k (_bR B)).comm p c)) }
 have hg_bij:∀ p,Function.Bijective (g.f p):=fun p=>by
   classical
   constructor
   · intro x y h
     refine Quotient.inductionOn' x (fun c₁ h => ?_) h
     refine Quotient.inductionOn' y (fun c₂ h => ?_) h
     change (Submodule.Quotient.mk ⟨Finsupp.lmapDomain k k (Sing.map (_bR B)) c₁,_⟩ :
         A_in_V.quotCpx.obj p) =
            Submodule.Quotient.mk ⟨Finsupp.lmapDomain k k (Sing.map (_bR B)) c₂,_⟩ at h
     have hsub:Finsupp.lmapDomain k k (Sing.map (_bR B)) (c₁ - c₂) ∈ _ch k A p:=by
       have h0:g.f p (Submodule.Quotient.mk (c₁ - c₂))=0 :=
         (map_sub (g.f p)
           (Submodule.Quotient.mk (p := _ch k {x : B | (x : X) ∈ A} p) c₁)
           (Submodule.Quotient.mk (p := _ch k {x : B | (x : X) ∈ A} p) c₂)).trans
           (sub_eq_zero.mpr h)
       exact (Submodule.Quotient.mk_eq_zero (A_in_V.sub p)).mp h0
     apply sub_eq_zero.mp
     change (Submodule.Quotient.mk (p := _ch k {x : B | (x : X) ∈ A} p) (c₁ - c₂)) = 0
     rw [Submodule.Quotient.mk_eq_zero]
     intro σ hσ
     have hinj:Function.Injective (Sing.map (_bR B) (p:=p)):=by
       intro s1 s2 hs;ext t;exact congrArg (fun f:Sing p X=>f t) hs
     have hmem:(Finsupp.lmapDomain k k (Sing.map (_bR B)) (c₁ - c₂))
         (Sing.map (_bR B) σ) ≠ 0:=by
       rw [Finsupp.lmapDomain_apply,Finsupp.mapDomain_apply hinj]
       exact hσ
     rintro _ ⟨t,rfl⟩
     exact hsub _ hmem ⟨t,rfl⟩
   · intro y
     refine Quotient.inductionOn' y fun ⟨c,hc⟩ => ?_
     have hc':(c:Sing p X →₀ k) ∈ _ch k A p ⊔ _ch k B p:=by
       have h2:(c:Sing p X →₀ k) ∈ _cq k 𝒱 p:=hc
       rwa [_aI] at h2
     obtain ⟨a,ha,b,hb,hab⟩:=(Submodule.mem_sup (p:=_ch k A p) (p':=_ch k B p)).mp hc'
     rcases (_Q k B p).2 ⟨b,hb⟩ with ⟨b',hb'⟩
     refine ⟨Submodule.Quotient.mk b',?_⟩
     change (Submodule.Quotient.mk ⟨Finsupp.lmapDomain k k (Sing.map (_bR B)) b',_⟩ :
         A_in_V.quotCpx.obj p) =
            Submodule.Quotient.mk ⟨c,hc⟩
     rw [← sub_eq_zero]
     have heq:Finsupp.lmapDomain k k (Sing.map (_bR B)) b' - c = -a:=by
       have hbv:Finsupp.lmapDomain k k (Sing.map (_bR B)) b'=b:=congrArg Subtype.val hb'
       rw [hbv];rw [show (c:Sing p X →₀ k)=a+b from hab.symm];abel
     exact (Submodule.Quotient.mk_eq_zero _).mpr (by
       change Finsupp.lmapDomain k k (Sing.map (_bR B)) b' - c ∈ _ch k A p
       rw [heq];exact Submodule.neg_mem _ ha)
 have hcomp : RelCpx.map k (_bR B) (A := {x : B | (x : X) ∈ A}) (B := A) (fun _ hx => hx) =
     Cpx.Hom.comp fC g:=by
   apply Cpx.Hom.ext;funext p;apply LinearMap.ext;intro x
   refine Quotient.inductionOn' x fun c=>rfl
 change Function.Bijective ((RelCpx.map k (_bR B) _).mapH n)
 rw [hcomp,Cpx.Hom.mapH_comp]
 have hg_q:Function.Bijective (g.mapH n):=by
   constructor
   · intro a b hab;induction a using Cpx.H_ind with | h x hx =>
     induction b using Cpx.H_ind with | h y hy =>
     rw [Cpx.Hom.mapH_mkH,Cpx.Hom.mapH_mkH,Cpx.mkH_eq_mkH_iff] at hab
     rw [Cpx.mkH_eq_mkH_iff]
     rcases hab with ⟨w,hw⟩
     rcases (hg_bij (n+1)).2 w with ⟨v,hv⟩
     refine ⟨v,(hg_bij n).1 (by rw [g.comm n,hv,hw,map_sub])⟩
   · intro c;induction c using Cpx.H_ind with | h x hx =>
     rcases (hg_bij n).2 x with ⟨y,hy⟩
     have hyZ : y ∈ (RelCpx k B {x : B | (x : X) ∈ A}).Z n := by
       cases n with
       | zero=>trivial
       | succ r=>exact (hg_bij r).1 (by rw [g.comm r,hy,hx,map_zero])
     exact ⟨(RelCpx k B {x : B | (x : X) ∈ A}).mkH n y hyZ, by rw [Cpx.Hom.mapH_mkH]; congr 1⟩
 exact (hfC_q n).comp hg_q
noncomputable def _cJ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (U V : Set X) :
   Cpx.Hom (SingCpx R (U ∩ V:Set X)) (_cB R U V) :=
 Cpx.Hom.comp (_cC R U V).i (_bG R (U ∩ V))
noncomputable def _cR (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (U V:Set X) :
   Cpx.SES (_bI R (U ∩ V)).toCpx (_cB R U V)
     (_bQ R (fun b:Bool=>if b then U else V)).toCpx :=
 _cC R U V
noncomputable def _b0 (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A B:Set X):Cpx R where
 obj p:=((Sing p X →₀ R) ⧸ _ch R A p) × ((Sing p X →₀ R) ⧸ _ch R B p)
 add _:=inferInstance
 mod _:=inferInstance
 d p:=LinearMap.prodMap ((RelCpx R X A).d p) ((RelCpx R X B).d p)
 dd p:=by
   apply LinearMap.ext;rintro ⟨a,b⟩
   exact Prod.ext (_lCF ((RelCpx R X A).dd p) a)
                  (_lCF ((RelCpx R X B).dd p) b)
noncomputable def _aX (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A B:Set X):Cpx R :=
 (_bQ R (fun b:Bool=>if b then A else B)).quotCpx
noncomputable def _b1 (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A B:Set X) :
   Cpx.SES (RelCpx R X (A ∩ B)) (_b0 R A B) (_aX R A B) where
 i :=
   { f := fun p =>
       { toFun := fun z =>
           (Submodule.mapQ _ _ LinearMap.id (fun _ hc σ hσ _ hx=>(hc σ hσ hx).1) z,
            Submodule.mapQ _ _ LinearMap.id (fun _ hc σ hσ _ hx=>(hc σ hσ hx).2) z)
         map_add':=fun x y=>Prod.ext (map_add _ x y) (map_add _ x y)
         map_smul':=fun r x=>Prod.ext (map_smul _ r x) (map_smul _ r x) }
     comm:=fun p x=>by
       refine Quotient.inductionOn' x fun c=>rfl }
 p :=
   { f := fun p =>
       let pA:((Sing p X →₀ R) ⧸ _ch R A p) →ₗ[R]
           ((Sing p X →₀ R) ⧸ _cq R (fun b:Bool=>if b then A else B) p) :=
         Submodule.mapQ _ _ LinearMap.id (fun _ hc=>by
           rw [_aI];exact Submodule.mem_sup_left hc)
       let pB:((Sing p X →₀ R) ⧸ _ch R B p) →ₗ[R]
           ((Sing p X →₀ R) ⧸ _cq R (fun b:Bool=>if b then A else B) p) :=
         Submodule.mapQ _ _ LinearMap.id (fun _ hc=>by
           rw [_aI];exact Submodule.mem_sup_right hc)
       pA.coprod (-pB)
     comm:=fun p ⟨x,y⟩=>by
       refine Quotient.inductionOn' x fun a=>Quotient.inductionOn' y fun b => ?_
       have hdm:_cq R (fun b:Bool=>if b then A else B) (p+1) ≤
           Submodule.comap (_cU R X p) (_cq R (fun b:Bool=>if b then A else B) p) :=
         fun _ hx=>(_bQ R (fun b:Bool=>if b then A else B)).d_mem p hx
       change Submodule.Quotient.mk (p:=_cq R (fun b:Bool=>if b then A else B) p) (_cU R X p a) +
              -(Submodule.Quotient.mk (p:=_cq R (fun b:Bool=>if b then A else B) p) (_cU R X p b)) =
              (Submodule.mapQ _ _ (_cU R X p) hdm)
                (Submodule.Quotient.mk (p:=_cq R (fun b:Bool=>if b then A else B) (p+1)) a +
                -(Submodule.Quotient.mk (p:=_cq R (fun b:Bool=>if b then A else B) (p+1)) b))
       rw [map_add,map_neg];rfl }
 i_inj p z1 z2 h:=by
   refine Quotient.inductionOn' z1 (fun a h => ?_) h
   refine Quotient.inductionOn' z2 (fun b h => ?_) h
   have h1:a - b ∈ _ch R A p :=
     (Submodule.Quotient.mk_eq_zero _).mp (sub_eq_zero.mpr (congrArg Prod.fst h))
   have h2:a - b ∈ _ch R B p :=
     (Submodule.Quotient.mk_eq_zero _).mp (sub_eq_zero.mpr (congrArg Prod.snd h))
   exact sub_eq_zero.mp ((Submodule.Quotient.mk_eq_zero _).mpr fun σ hσ y hy=>⟨h1 σ hσ hy,h2 σ hσ hy⟩)
 p_surj p z:=by
   refine Quotient.inductionOn' z fun c => ?_
   exact ⟨(Submodule.Quotient.mk c,0),by
     change Submodule.Quotient.mk (p:=_cq R (fun b:Bool=>if b then A else B) p) c +
       -(Submodule.Quotient.mk (p:=_cq R (fun b:Bool=>if b then A else B) p) 0)=_
     simp;rfl⟩
 exact p:=by
   ext ⟨x,y⟩
   refine Quotient.inductionOn' x fun a=>Quotient.inductionOn' y fun b => ?_
   constructor
   · rintro ⟨z,hz⟩
     refine Quotient.inductionOn' z (fun (c:Sing p X →₀ R) hz => ?_) hz
     have h1:c - a ∈ _ch R A p :=
       (Submodule.Quotient.mk_eq_zero _).mp (sub_eq_zero.mpr (congrArg Prod.fst hz))
     have h2:c - b ∈ _ch R B p :=
       (Submodule.Quotient.mk_eq_zero _).mp (sub_eq_zero.mpr (congrArg Prod.snd hz))
     have hsub_eq:a - b=(c - b) + -(c - a):=by abel
     have hmem:a - b ∈ _cq R (fun b:Bool=>if b then A else B) p:=by
       rw [hsub_eq,_aI,Submodule.mem_sup]
       exact ⟨-(c - a),Submodule.neg_mem _ h1,c - b,h2,by abel⟩
     change Submodule.Quotient.mk (p:=_cq R (fun b:Bool=>if b then A else B) p) a +
            -(Submodule.Quotient.mk (p:=_cq R (fun b:Bool=>if b then A else B) p) b)=0
     rw [← sub_eq_add_neg,← Submodule.Quotient.mk_sub,Submodule.Quotient.mk_eq_zero]
     exact hmem
   · intro hab
     change Submodule.Quotient.mk (p:=_cq R (fun b:Bool=>if b then A else B) p) a +
            -(Submodule.Quotient.mk (p:=_cq R (fun b:Bool=>if b then A else B) p) b)=0 at hab
     rw [← sub_eq_add_neg,← Submodule.Quotient.mk_sub,Submodule.Quotient.mk_eq_zero,
         _aI,Submodule.mem_sup] at hab
     rcases hab with ⟨u,hu,v,hv,huv⟩
     refine ⟨Submodule.Quotient.mk (a - u),?_⟩
     refine Prod.ext ?_ ?_
     · change Submodule.Quotient.mk (a - u)=Submodule.Quotient.mk a
       rw [← sub_eq_zero]
       change Submodule.Quotient.mk (a - u - a)=0
       rw [Submodule.Quotient.mk_eq_zero]
       have:a - u - a = -u:=by abel
       rw [this];exact Submodule.neg_mem _ hu
     · change Submodule.Quotient.mk (a - u)=Submodule.Quotient.mk b
       rw [← sub_eq_zero]
       change Submodule.Quotient.mk (a - u - b)=0
       rw [Submodule.Quotient.mk_eq_zero]
       have:a - u - b=v:=by
         have:a - b=u+v:=huv.symm
         calc a - u - b=(a - b) - u:=by abel
           _=(u+v) - u:=by rw [this]
           _=v:=by abel
       rw [this];exact hv
abbrev _cH (d : ℕ):=Metric.sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1
noncomputable def _ca (d : ℕ):EuclideanSpace ℝ (Fin (d+2)) :=
 EuclideanSpace.single (Fin.last (d+1)) (1 : ℝ)
noncomputable def _cg (d : ℕ):EuclideanSpace ℝ (Fin (d+2)) :=
 EuclideanSpace.single (Fin.last (d+1)) (-1 : ℝ)
def _b4 (d : ℕ):Set (_cH (d+1)) :=
 {x | x.1 ≠ _cg d}
def _b3 (d : ℕ):Set (_cH (d+1)) :=
 {x | x.1 ≠ _ca d}
lemma _av (d : ℕ):IsOpen (_b4 d) :=
 isOpen_ne.preimage continuous_subtype_val
lemma _au (d : ℕ):IsOpen (_b3 d) :=
 isOpen_ne.preimage continuous_subtype_val
lemma _o (d : ℕ):_b4 d ∪ _b3 d=Set.univ:=by
 ext x;simp only [_b4,_b3,Set.mem_union,Set.mem_ofPred_eq,Set.mem_univ,iff_true]
 by_contra h;push Not at h
 have:=congrArg (fun v:EuclideanSpace ℝ (Fin (d+2))=>v (Fin.last (d+1))) (h.1.symm.trans h.2)
 simp [_cg,_ca] at this;norm_num at this
lemma _G (d : ℕ):ContractibleSpace (_b4 d):=by
 let np:_b4 d:=⟨⟨_ca d,by simp [_ca]⟩,by
   intro h
   have:=congrArg (fun v:EuclideanSpace ℝ (Fin (d+2))=>v (Fin.last (d+1))) h
   simp [_ca,_cg] at this;norm_num at this⟩
 have hne:∀ (t:unitInterval) (x:_b4 d),
     (1 - (t : ℝ)) • x.1.1+(t : ℝ) • _ca d ≠ 0:=by
   intro t x h0
   by_cases ht1:(t : ℝ)=1
   · rw [ht1,sub_self,zero_smul,zero_add,one_smul] at h0
     have:=congrArg norm h0;simp [_ca] at this
   · by_cases ht0:(t : ℝ)=0
     · rw [ht0,sub_zero,one_smul,zero_smul,add_zero] at h0
       have:=x.1.2;rw [Metric.mem_sphere,dist_zero_right,h0,norm_zero] at this;norm_num at this
     · have h1:0 < 1 - (t : ℝ):=by linarith [t.2.2,lt_of_le_of_ne t.2.2 ht1]
       have hx:x.1.1 = -(((t : ℝ) / (1 - (t : ℝ))) • _ca d):=by
         have:=eq_neg_of_add_eq_zero_left h0
         have:=congrArg (fun v=>(1 - (t : ℝ))⁻¹ • v) this
         simpa [smul_smul,inv_mul_cancel₀ h1.ne',div_eq_inv_mul] using this
       have hnx : ‖x.1.1‖ = 1:=by simpa [Metric.mem_sphere] using x.1.2
       have hnn : ‖_ca d‖ = 1:=by simp [_ca]
       rw [hx,norm_neg,norm_smul,hnn,mul_one,
         Real.norm_of_nonneg (div_nonneg t.2.1 h1.le)] at hnx
       have heq:(t : ℝ)=1 - (t : ℝ):=(div_eq_one_iff_eq h1.ne').mp hnx
       rw [show (t : ℝ) / (1 - (t : ℝ))=1 from hnx,one_smul] at hx
       have hsp : -_ca d=_cg d:=by
         ext i;simp [_ca,_cg,EuclideanSpace.single_apply];split_ifs <;> ring
       exact x.2 (hx.trans hsp)
 have hns:∀ (t:unitInterval) (x:_b4 d),
     ‖(1 - (t : ℝ)) • x.1.1+(t : ℝ) • _ca d‖⁻¹ •
       ((1 - (t : ℝ)) • x.1.1+(t : ℝ) • _ca d) ≠ _cg d:=by
   intro t x h0
   set v:=(1 - (t : ℝ)) • x.1.1+(t : ℝ) • _ca d
   have hvn:0 < ‖v‖ := norm_pos_iff.mpr (hne t x)
   have hv:v = ‖v‖ • _cg d:=by
     have:=congrArg (fun w => ‖v‖ • w) h0
     simpa [smul_smul,mul_inv_cancel₀ hvn.ne'] using this
   by_cases ht1:(t : ℝ)=1
   · have:_ca d = ‖v‖ • _cg d:=by simpa [v,ht1] using hv
     have hc:=congrArg (fun w:EuclideanSpace ℝ (Fin (d+2))=>w (Fin.last (d+1))) this
     simp [_ca,_cg] at hc;linarith
   · have h1:0 < 1 - (t : ℝ):=lt_of_le_of_ne (by linarith [t.2.2]) (fun h=>ht1 (by linarith))
     have hsp:_ca d = -_cg d:=by
       ext i;simp [_ca,_cg,EuclideanSpace.single_apply];split_ifs <;> ring
     have hx:(1 - (t : ℝ)) • x.1.1=(‖v‖ + (t : ℝ)) • _cg d:=by
       change (1 - (t : ℝ)) • x.1.1+(t : ℝ) • _ca d = ‖v‖ • _cg d at hv
       rw [hsp,smul_neg] at hv
       calc (1 - (t : ℝ)) • x.1.1 = ‖v‖ • _cg d+(t : ℝ) • _cg d :=
             eq_add_of_sub_eq hv
         _=(‖v‖ + (t : ℝ)) • _cg d:=(add_smul _ _ _).symm
     have hnx : ‖x.1.1‖ = 1:=by simpa [Metric.mem_sphere] using x.1.2
     have hns1 : ‖_cg d‖ = 1:=by simp [_cg]
     have hnrm:=congrArg norm hx
     rw [norm_smul,norm_smul,hnx,hns1,mul_one,mul_one,
         Real.norm_of_nonneg h1.le,Real.norm_of_nonneg (by linarith [hvn,t.2.1])] at hnrm
     have hx':x.1.1=_cg d:=by
       rw [← hnrm] at hx
       exact smul_right_injective _ h1.ne' hx
     exact x.2 hx'
 let invT (t:unitInterval):unitInterval :=
   ⟨1 - (t : ℝ),⟨by linarith [t.2.2],by linarith [t.2.1]⟩⟩
 have hne':∀ (t:unitInterval) (x:_b4 d),(t : ℝ) • x.1.1+(1 - (t : ℝ)) • _ca d ≠ 0:=by
   intro t x
   have:=hne (invT t) x
   have hs:(1 - (invT t : ℝ))=(t : ℝ):=by dsimp [invT];ring
   simpa only [hs,invT] using this
 have hns':∀ (t:unitInterval) (x:_b4 d),
     ‖(t : ℝ) • x.1.1+(1 - (t : ℝ)) • _ca d‖⁻¹ •
       ((t : ℝ) • x.1.1+(1 - (t : ℝ)) • _ca d) ≠ _cg d:=by
   intro t x
   have:=hns (invT t) x
   have hs:(1 - (invT t : ℝ))=(t : ℝ):=by dsimp [invT];ring
   simpa only [hs,invT] using this
 refine ⟨⟨{
   toFun:=ContinuousMap.const _ ()
   invFun:=ContinuousMap.const _ np
   left_inv := ⟨{
     toFun:=fun tx =>
       ⟨⟨‖(tx.1 : ℝ) • tx.2.1.1+(1 - (tx.1 : ℝ)) • _ca d‖⁻¹ •
           ((tx.1 : ℝ) • tx.2.1.1+(1 - (tx.1 : ℝ)) • _ca d),by
         rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_inv,norm_norm]
         exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne' tx.1 tx.2))⟩,
         hns' tx.1 tx.2⟩
     continuous_toFun:=by
       have hc:Continuous fun tx:unitInterval × _b4 d =>
           (tx.1 : ℝ) • tx.2.1.1+(1 - (tx.1 : ℝ)) • _ca d :=
         ((continuous_subtype_val.comp continuous_fst).smul
           (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).add
           ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const)
       exact ((hc.norm.inv₀ fun tx=>norm_ne_zero_iff.mpr (hne' tx.1 tx.2)).smul hc).subtype_mk _
         |>.subtype_mk _
     map_zero_left:=fun x=>by
       apply Subtype.ext;apply Subtype.ext
       have hn1 : ‖_ca d‖ = 1:=by simp [_ca]
       simp [hn1,np]
     map_one_left:=fun x=>by
       apply Subtype.ext;apply Subtype.ext
       have hx1 : ‖x.1.1‖ = 1:=by simpa [Metric.mem_sphere] using x.1.2
       simp [hx1] }⟩
   right_inv:=ContinuousMap.Homotopic.refl _ }⟩⟩
lemma _F (d : ℕ):ContractibleSpace (_b3 d):=by
 have:=_G d
 let e:_b4 d ≃ₜ _b3 d :=
   { toFun := fun x => ⟨⟨-x.1.1, by simp [Metric.mem_sphere.mp x.1.2]⟩, fun h => by
       apply x.2
       have hsp : -_ca d=_cg d:=by
         ext i;simp [_ca,_cg];split_ifs <;> ring
       calc x.1.1 = -(-x.1.1):=(neg_neg _).symm
         _ = -_ca d:=congrArg Neg.neg h
         _=_cg d:=hsp⟩
     invFun:=fun x=>⟨⟨-x.1.1,by simp [Metric.mem_sphere.mp x.1.2]⟩,fun h=>by
       apply x.2
       have hnp : -_cg d=_ca d:=by
         ext i;simp [_ca,_cg];split_ifs <;> ring
       calc x.1.1 = -(-x.1.1):=(neg_neg _).symm
         _ = -_cg d:=congrArg Neg.neg h
         _=_ca d:=hnp⟩
     left_inv:=fun x=>by ext;simp
     right_inv:=fun x=>by ext;simp
     continuous_toFun:=((continuous_subtype_val.comp continuous_subtype_val).neg.subtype_mk
       (fun x=>by simp [Metric.mem_sphere.mp x.1.2])).subtype_mk _
     continuous_invFun:=((continuous_subtype_val.comp continuous_subtype_val).neg.subtype_mk
       (fun x=>by simp [Metric.mem_sphere.mp x.1.2])).subtype_mk _ }
 exact e.contractibleSpace_iff.mp this
noncomputable def _bi (d : ℕ) :
   ContinuousMap.HomotopyEquiv (_b4 d ∩ _b3 d:Set (_cH (d+1))) (_cH d):=by
 let drop (v:EuclideanSpace ℝ (Fin (d+2))):EuclideanSpace ℝ (Fin (d+1)) :=
   (EuclideanSpace.equiv (Fin (d+1)) ℝ).symm (fun i=>v i.castSucc)
 let lift (u:EuclideanSpace ℝ (Fin (d+1))):EuclideanSpace ℝ (Fin (d+2)) :=
   (EuclideanSpace.equiv (Fin (d+2)) ℝ).symm (Fin.snoc u 0)
 have hdrop_ne:∀ x:(_b4 d ∩ _b3 d:Set (_cH (d+1))),drop x.1.1 ≠ 0:=by
   intro x h0
   have hall:∀ i:Fin (d+1),x.1.1 i.castSucc=0:=fun i =>
     congrArg (fun v:EuclideanSpace ℝ (Fin (d+1))=>v i) h0
   have hnorm : ‖x.1.1‖ ^ 2=(x.1.1 (Fin.last (d+1))) ^ 2:=by
     rw [EuclideanSpace.norm_sq_eq]
     trans ‖x.1.1 (Fin.last (d+1))‖ ^ 2
     · refine Finset.sum_eq_single (Fin.last (d+1)) (fun i _ hi => ?_)
         (fun h=>absurd (Finset.mem_univ _) h)
       have:i=(⟨i.val,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun h=>hi (Fin.ext h))⟩:Fin (d+1)).castSucc:=rfl
       rw [this,hall];simp
     · rw [Real.norm_eq_abs,sq_abs]
   have hx1 : ‖x.1.1‖ = 1:=by simp [Metric.mem_sphere.mp x.1.2]
   rw [hx1,one_pow] at hnorm
   rcases sq_eq_one_iff.mp hnorm.symm with hpos | hneg
   · exact x.2.2 (by
       ext i;refine Fin.lastCases ?_ ?_ i
       · simp [_ca,hpos]
       · intro j;simp [_ca,Fin.castSucc_ne_last,hall j])
   · exact x.2.1 (by
       ext i;refine Fin.lastCases ?_ ?_ i
       · simp [_cg,hneg]
       · intro j;simp [_cg,Fin.castSucc_ne_last,hall j])
 have hlift_drop:∀ x,(lift (drop x)) (Fin.last (d+1))=0:=by
   intro x;simp [lift]
 have hlift_mem:∀ u:_cH d,lift u.1 ∈ Metric.sphere (0:EuclideanSpace ℝ (Fin (d+2))) 1 ∧
     lift u.1 ≠ _cg d ∧ lift u.1 ≠ _ca d:=by
   intro u
   refine ⟨?_,?_,?_⟩
   · rw [Metric.mem_sphere,dist_zero_right]
     have hsq : ‖lift u.1‖ ^ 2 = ‖u.1‖ ^ 2:=by
       rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_castSucc]
       simp [lift,Fin.snoc_castSucc,Fin.snoc_last]
     have hu1 : ‖u.1‖ = 1:=by simpa [Metric.mem_sphere] using u.2
     rw [hu1,one_pow] at hsq
     nlinarith [norm_nonneg (lift u.1)]
   · intro h
     have:=congrArg (fun v:EuclideanSpace ℝ (Fin (d+2))=>v (Fin.last (d+1))) h
     simp [lift,_cg] at this
   · intro h
     have:=congrArg (fun v:EuclideanSpace ℝ (Fin (d+2))=>v (Fin.last (d+1))) h
     simp [lift,_ca] at this
 have hdrop_cont:Continuous drop :=
   (EuclideanSpace.equiv (Fin (d+1)) ℝ).symm.continuous.comp
     (continuous_pi fun i=>(EuclideanSpace.proj i.castSucc).continuous)
 have hlift_cont:Continuous lift :=
   (EuclideanSpace.equiv (Fin (d+2)) ℝ).symm.continuous.comp
     (continuous_pi fun i=>Fin.lastCases (by simp [Fin.snoc_last];exact continuous_const)
       (fun j=>by simp [Fin.snoc_castSucc];exact (EuclideanSpace.proj j).continuous) i)
 have hdrop_norm_pos:∀ x:(_b4 d ∩ _b3 d:Set (_cH (d+1))),
     0 < ‖drop x.1.1‖ := fun x=>norm_pos_iff.mpr (hdrop_ne x)
 let r:C((_b4 d ∩ _b3 d:Set (_cH (d+1))),_cH d) :=
   ⟨fun x=>⟨‖drop x.1.1‖⁻¹ • drop x.1.1,by
     rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_inv,norm_norm]
     exact inv_mul_cancel₀ (hdrop_norm_pos x).ne'⟩,
     (((hdrop_cont.comp (continuous_subtype_val.comp continuous_subtype_val)).norm.inv₀
       (fun x=>(hdrop_norm_pos x).ne')).smul
       (hdrop_cont.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk
       (fun x=>by
         rw [Metric.mem_sphere,dist_zero_right]
         change ‖‖drop x.1.1‖⁻¹ • drop x.1.1‖ = 1
         rw [norm_smul,norm_inv,norm_norm]
         exact inv_mul_cancel₀ (hdrop_norm_pos x).ne')⟩
 let j:C(_cH d,(_b4 d ∩ _b3 d:Set (_cH (d+1)))) :=
   ⟨fun u=>⟨⟨lift u.1,(hlift_mem u).1⟩,(hlift_mem u).2.1,(hlift_mem u).2.2⟩,
     (hlift_cont.comp continuous_subtype_val).subtype_mk _ |>.subtype_mk _⟩
 have hpath_ne:∀ (t:unitInterval) (x:(_b4 d ∩ _b3 d:Set (_cH (d+1)))),
     (1 - (t : ℝ)) • x.1.1+(t : ℝ) • lift (‖drop x.1.1‖⁻¹ • drop x.1.1) ≠ 0:=by
   intro t x h0
   have hlast:=congrArg (fun v:EuclideanSpace ℝ (Fin (d+2))=>v (Fin.last (d+1))) h0
   have hdrop_eq:∀ i:Fin (d+1),
       ((1 - (t : ℝ))+(t : ℝ) * ‖drop x.1.1‖⁻¹) * x.1.1 i.castSucc=0:=by
     intro i
     have hc:=congrArg (fun v:EuclideanSpace ℝ (Fin (d+2))=>v i.castSucc) h0
     have hl:lift (‖drop x.1.1‖⁻¹ • drop x.1.1) i.castSucc = ‖drop x.1.1‖⁻¹ * x.1.1 i.castSucc:=by
       simp [lift,drop,Fin.snoc_castSucc]
     simpa [hl,add_mul,mul_assoc] using hc
   have hpos_coeff:0 < (1 - (t : ℝ))+(t : ℝ) * ‖drop x.1.1‖⁻¹ := by
     by_cases ht:(t : ℝ)=0
     · simp [ht]
     · have:0 < (t : ℝ):=lt_of_le_of_ne t.2.1 (Ne.symm ht)
       have h1:0 ≤ 1 - (t : ℝ):=by linarith [t.2.2]
       have h2:0 < (t : ℝ) * ‖drop x.1.1‖⁻¹ := mul_pos this (inv_pos.mpr (hdrop_norm_pos x))
       linarith
   apply hdrop_ne x
   ext i;exact (mul_eq_zero.mp (hdrop_eq i)).resolve_left hpos_coeff.ne'
 have hpath_drop_ne:∀ (t:unitInterval) (x:(_b4 d ∩ _b3 d:Set (_cH (d+1)))),
     drop (‖(1 - (t : ℝ)) • x.1.1+(t : ℝ) • lift (‖drop x.1.1‖⁻¹ • drop x.1.1)‖⁻¹ •
       ((1 - (t : ℝ)) • x.1.1+(t : ℝ) • lift (‖drop x.1.1‖⁻¹ • drop x.1.1))) ≠ 0:=by
   intro t x h0
   set v:=(1 - (t : ℝ)) • x.1.1+(t : ℝ) • lift (‖drop x.1.1‖⁻¹ • drop x.1.1)
   have hvn:0 < ‖v‖ := norm_pos_iff.mpr (hpath_ne t x)
   have hpos_coeff:0 < (1 - (t : ℝ))+(t : ℝ) * ‖drop x.1.1‖⁻¹ := by
     by_cases ht:(t : ℝ)=0
     · simp [ht]
     · have:0 < (t : ℝ):=lt_of_le_of_ne t.2.1 (Ne.symm ht)
       have h1:0 ≤ 1 - (t : ℝ):=by linarith [t.2.2]
       linarith [mul_pos this (inv_pos.mpr (hdrop_norm_pos x))]
   apply hdrop_ne x;ext i
   have hc:=congrArg (fun w:EuclideanSpace ℝ (Fin (d+1))=>w i) h0
   have hl:lift (‖drop x.1.1‖⁻¹ • drop x.1.1) i.castSucc = ‖drop x.1.1‖⁻¹ * x.1.1 i.castSucc:=by
     simp [lift,drop,Fin.snoc_castSucc]
   have hc' : ‖v‖⁻¹ * (((1 - (t : ℝ))+(t : ℝ) * ‖drop x.1.1‖⁻¹) * x.1.1 i.castSucc)=0:=by
     have hc1 : ‖v‖⁻¹ * ((1 - (t : ℝ)) * x.1.1 i.castSucc +
         (t : ℝ) * lift (‖drop x.1.1‖⁻¹ • drop x.1.1) i.castSucc)=0:=hc
     rw [hl] at hc1
     linarith [hc1]
   exact ((mul_eq_zero.mp hc').resolve_left (inv_ne_zero hvn.ne') |> mul_eq_zero.mp).resolve_left hpos_coeff.ne'
 have hnot_poles:∀ (t:unitInterval) (x:(_b4 d ∩ _b3 d:Set (_cH (d+1)))),
     let w := ‖(1 - (t : ℝ)) • x.1.1+(t : ℝ) • lift (‖drop x.1.1‖⁻¹ • drop x.1.1)‖⁻¹ •
       ((1 - (t : ℝ)) • x.1.1+(t : ℝ) • lift (‖drop x.1.1‖⁻¹ • drop x.1.1))
     w ≠ _cg d ∧ w ≠ _ca d:=by
   intro t x
   constructor
   · intro h;apply hpath_drop_ne t x;rw [h];ext i;simp [drop,_cg,Fin.castSucc_ne_last]
   · intro h;apply hpath_drop_ne t x;rw [h];ext i;simp [drop,_ca,Fin.castSucc_ne_last]
 let invT (t:unitInterval):unitInterval :=
   ⟨1 - (t : ℝ),⟨by linarith [t.2.2],by linarith [t.2.1]⟩⟩
 have hpath_ne':∀ (t:unitInterval) (x:(_b4 d ∩ _b3 d:Set (_cH (d+1)))),
     (t : ℝ) • x.1.1+(1 - (t : ℝ)) • lift (‖drop x.1.1‖⁻¹ • drop x.1.1) ≠ 0:=by
   intro t x
   have:=hpath_ne (invT t) x
   have hs:(1 - (invT t : ℝ))=(t : ℝ):=by dsimp [invT];ring
   simpa only [hs,invT] using this
 have hnot_poles':∀ (t:unitInterval) (x:(_b4 d ∩ _b3 d:Set (_cH (d+1)))),
     let w := ‖(t : ℝ) • x.1.1+(1 - (t : ℝ)) • lift (‖drop x.1.1‖⁻¹ • drop x.1.1)‖⁻¹ •
       ((t : ℝ) • x.1.1+(1 - (t : ℝ)) • lift (‖drop x.1.1‖⁻¹ • drop x.1.1))
     w ≠ _cg d ∧ w ≠ _ca d:=by
   intro t x
   have:=hnot_poles (invT t) x
   have hs:(1 - (invT t : ℝ))=(t : ℝ):=by dsimp [invT];ring
   simpa only [hs,invT] using this
 exact {
   toFun:=r
   invFun:=j
   left_inv := ⟨{
     toFun:=fun tx =>
       let v:=(tx.1 : ℝ) • tx.2.1.1+(1 - (tx.1 : ℝ)) • lift (‖drop tx.2.1.1‖⁻¹ • drop tx.2.1.1)
       ⟨⟨‖v‖⁻¹ • v,by
         rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_inv,norm_norm]
         exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hpath_ne' tx.1 tx.2))⟩,
         hnot_poles' tx.1 tx.2⟩
     continuous_toFun:=by
       let vfun:unitInterval × (_b4 d ∩ _b3 d:Set (_cH (d+1))) →
           EuclideanSpace ℝ (Fin (d+2)) :=
         fun tx=>(tx.1 : ℝ) • tx.2.1.1+(1 - (tx.1 : ℝ)) • lift (‖drop tx.2.1.1‖⁻¹ • drop tx.2.1.1)
       have hvc:Continuous vfun :=
         ((continuous_subtype_val.comp continuous_fst).smul
           (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).add
           ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
             (hlift_cont.comp (continuous_subtype_val.comp (r.continuous.comp continuous_snd))))
       exact ((hvc.norm.inv₀ fun tx=>norm_ne_zero_iff.mpr (hpath_ne' tx.1 tx.2)).smul hvc).subtype_mk _
         |>.subtype_mk _
     map_zero_left:=fun x=>by
       apply Subtype.ext;apply Subtype.ext
       have hl1 : ‖lift (‖drop x.1.1‖⁻¹ • drop x.1.1)‖ = 1:=by
         have h:=(hlift_mem (r x)).1
         rw [Metric.mem_sphere,dist_zero_right] at h
         exact h
       simp [j,r,hl1]
     map_one_left:=fun x=>by
       apply Subtype.ext;apply Subtype.ext
       have hx1 : ‖x.1.1‖ = 1:=by simpa [Metric.mem_sphere] using x.1.2
       simp [hx1] }⟩
   right_inv:=by
     have:r.comp j=ContinuousMap.id _:=by
       ext u i
       have hdl:drop (lift u.1)=u.1:=by ext k;simp [drop,lift,Fin.snoc_castSucc]
       have hu1 : ‖u.1‖ = 1:=by simp [Metric.mem_sphere.mp u.2]
       simp [r,j,hdl,hu1]
     exact this ▸ ContinuousMap.Homotopic.refl _ }
section LocalHomologyThm
lemma _k {R : Type} [CommRing R] {C D : Cpx R}
   (φ : Cpx.Hom C D) (hbij:∀ p,Function.Bijective (φ.f p)) (n : ℕ) :
   Function.Bijective (φ.mapH n):=by
 constructor
 · intro a b hab
   induction a using Cpx.H_ind with | h x hx =>
   induction b using Cpx.H_ind with | h y hy =>
   rw [Cpx.Hom.mapH_mkH,Cpx.Hom.mapH_mkH] at hab
   rw [Cpx.mkH_eq_mkH_iff] at hab ⊢
   rcases hab with ⟨w,hw⟩
   rcases (hbij (n+1)).2 w with ⟨v,hv⟩
   exact ⟨v,(hbij n).1 (by rw [φ.comm n,hv,hw,map_sub])⟩
 · intro c
   induction c using Cpx.H_ind with | h x hx =>
   rcases (hbij n).2 x with ⟨y,hy⟩
   have hyZ:y ∈ C.Z n:=by
     cases n with
     | zero=>trivial
     | succ r=>exact (hbij r).1 (by rw [φ.comm r,hy,hx,map_zero])
   exact ⟨C.mkH n y hyZ,by rw [Cpx.Hom.mapH_mkH];congr 1⟩
lemma _aL {k : Type} [CommRing k] {A B C A' B' C' : Cpx k}
   (S:Cpx.SES A B C) (S':Cpx.SES A' B' C')
   (fA:Cpx.Hom A A') (fB:Cpx.Hom B B') (fC:Cpx.Hom C C')
   (h1:∀ p x,fB.f p (S.i.f p x)=S'.i.f p (fA.f p x))
   (h2:∀ p x,fC.f p (S.p.f p x)=S'.p.f p (fB.f p x))
   (hfA:Cpx.QuasiIso fA) (hfB:Cpx.QuasiIso fB) :
   Cpx.QuasiIso fC:=by
 intro n
 have hsqI:∀ m x,fB.mapH m (S.i.mapH m x)=S'.i.mapH m (fA.mapH m x):=fun m x=>by
   induction x using Cpx.H_ind with | h a ha =>
   simp only [Cpx.Hom.mapH_mkH];congr 1;exact h1 m a
 have hsqP:∀ m x,fC.mapH m (S.p.mapH m x)=S'.p.mapH m (fB.mapH m x):=fun m x=>by
   induction x using Cpx.H_ind with | h b hb =>
   simp only [Cpx.Hom.mapH_mkH];congr 1;exact h2 m b
 have hsqD:∀ m x,fA.mapH m (S.delta m x)=S'.delta m (fC.mapH (m+1) x):=fun m x =>
   _lCF (S.delta_nat S' fA fB fC h1 h2 m) x
 cases n with
 | zero =>
   constructor
   · intro x y hxy
     suffices h:∀ z,fC.mapH 0 z=0 → z=0 from sub_eq_zero.mp (h (x - y) (by rw [map_sub,hxy,sub_self]))
     intro z hz
     rcases S.p_mapH_zero_surj z with ⟨b,rfl⟩
     have hb':fB.mapH 0 b ∈ LinearMap.ker (S'.p.mapH 0):=by
       rw [LinearMap.mem_ker,← hsqP 0];exact hz
     rw [← S'.exact_B 0] at hb'
     rcases hb' with ⟨a',ha'⟩
     rcases (hfA 0).2 a' with ⟨a,rfl⟩
     have hba:S.i.mapH 0 a=b:=(hfB 0).1 (by rw [hsqI 0];exact ha')
     rw [← hba]
     have:S.i.mapH 0 a ∈ LinearMap.ker (S.p.mapH 0):=by rw [← S.exact_B 0];exact ⟨a,rfl⟩
     exact this
   · intro y
     rcases S'.p_mapH_zero_surj y with ⟨b',rfl⟩
     rcases (hfB 0).2 b' with ⟨b,rfl⟩
     exact ⟨S.p.mapH 0 b,hsqP 0 b⟩
 | succ m =>
   constructor
   · intro x y hxy
     suffices h:∀ z,fC.mapH (m+1) z=0 → z=0 from sub_eq_zero.mp (h (x - y) (by rw [map_sub,hxy,sub_self]))
     intro z hz
     have h4:fA.mapH m (S.delta m z)=0:=by rw [hsqD m,hz,map_zero]
     have hd0:S.delta m z=0:=(hfA m).1 (by rw [h4,map_zero])
     have hz':z ∈ LinearMap.range (S.p.mapH (m+1)):=by rw [S.exact_C m];exact hd0
     rcases hz' with ⟨b,rfl⟩
     have h2:fB.mapH (m+1) b ∈ LinearMap.ker (S'.p.mapH (m+1)):=by
       rw [LinearMap.mem_ker,← hsqP (m+1)];exact hz
     rw [← S'.exact_B (m+1)] at h2
     rcases h2 with ⟨a',ha'⟩
     rcases (hfA (m+1)).2 a' with ⟨a,rfl⟩
     have hba:S.i.mapH (m+1) a=b:=(hfB (m+1)).1 (by rw [hsqI (m+1)];exact ha')
     rw [← hba]
     have:S.i.mapH (m+1) a ∈ LinearMap.ker (S.p.mapH (m+1)):=by rw [← S.exact_B (m+1)];exact ⟨a,rfl⟩
     exact this
   · intro y
     have hy4:S'.delta m y ∈ LinearMap.ker (S'.i.mapH m):=by
       rw [← S'.exact_A m];exact ⟨y,rfl⟩
     rcases (hfA m).2 (S'.delta m y) with ⟨x4,hx4⟩
     have hx4k:S.i.mapH m x4=0:=(hfB m).1 (by rw [hsqI m,hx4,map_zero];exact hy4)
     have hx4r:x4 ∈ LinearMap.range (S.delta m):=by rw [S.exact_A m];exact hx4k
     rcases hx4r with ⟨x3,rfl⟩
     have hdiff:y - fC.mapH (m+1) x3 ∈ LinearMap.ker (S'.delta m):=by
       rw [LinearMap.mem_ker,map_sub,← hsqD m,hx4,sub_self]
     rw [← S'.exact_C m] at hdiff
     rcases hdiff with ⟨z2,hz2⟩
     rcases (hfB (m+1)).2 z2 with ⟨x2,rfl⟩
     refine ⟨x3+S.p.mapH (m+1) x2,?_⟩
     rw [map_add,hsqP (m+1),hz2,add_sub_cancel]
lemma _g (e : ℕ):PathConnectedSpace (_cH (e+1)):=by
 haveI:=_G e
 haveI:=_F e
 have h1:IsPathConnected (_b4 e):=isPathConnected_iff_pathConnectedSpace.mpr inferInstance
 have h2:IsPathConnected (_b3 e):=isPathConnected_iff_pathConnectedSpace.mpr inferInstance
 have hne_i:(_b4 e ∩ _b3 e).Nonempty:=by
   let w:EuclideanSpace ℝ (Fin (e+2)):=EuclideanSpace.single ⟨0,by omega⟩ 1
   refine ⟨⟨w,by simp [w]⟩,?_,?_⟩
   · intro h
     have:=congrArg (fun v:EuclideanSpace ℝ (Fin (e+2))=>v (Fin.last (e+1))) h
     simp [w,_cg,show (⟨0,by omega⟩:Fin (e+2)) ≠ Fin.last (e+1) by
       intro he;have:=congrArg Fin.val he;simp at this] at this
   · intro h
     have:=congrArg (fun v:EuclideanSpace ℝ (Fin (e+2))=>v (Fin.last (e+1))) h
     simp [w,_ca,show (⟨0,by omega⟩:Fin (e+2)) ≠ Fin.last (e+1) by
       intro he;have:=congrArg Fin.val he;simp at this] at this
 have hunion:_b4 e ∪ _b3 e=Set.univ:=by
   ext x;constructor
   · intro _;trivial
   · intro _;by_cases h:x.1=_cg e
     · right;intro hn
       have:=congrArg (fun v:EuclideanSpace ℝ (Fin (e+2))=>v (Fin.last (e+1))) (h.symm.trans hn)
       simp [_cg,_ca] at this;norm_num at this
     · left;exact h
 have hpc:IsPathConnected (Set.univ:Set (_cH (e+1))):=by
   rw [← hunion];exact h1.union h2 hne_i
 exact { nonempty := ⟨⟨_ca e, by simp [_ca]⟩⟩
         joined:=fun x y=>by
           rcases hpc.joinedIn x trivial y trivial with ⟨γ,_⟩;exact ⟨γ⟩ }
lemma _r (e : ℕ):ConnectedSpace (_cH (e+1)) :=
 haveI:=_g e;inferInstance
lemma _p (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (W:Set X) (i : ℕ):Function.Bijective ((_bG R W).mapH i) :=
 _k (_bG R W) (_Q R W) i
lemma _bL (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
   (f:C(X,Y)) (c:Sing 0 X →₀ R):aug R Y ((SingCpx.map R f).f 0 c)=aug R X c:=by
 have:(aug R Y).comp ((SingCpx.map R f).f 0)=aug R X:=by
   apply Finsupp.lhom_ext';intro σ;apply LinearMap.ext_ring
   simp [aug,SingCpx.map,Finsupp.lmapDomain_apply]
 exact _lCF this c
lemma _aB (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (W:Set X) (c:Sing 0 W →₀ R) :
   aug R W c=aug R X ((_bG R W).f 0 c).1 :=
 (_bL R (_bR W) c).symm
lemma _S (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (W:Set X) (c:(_bI R W).toCpx.obj 0) :
   aug R W ((LinearEquiv.ofBijective ((_bG R W).f 0) (_Q R W 0)).symm c) =
   aug R X c.1:=by
 let e:=LinearEquiv.ofBijective ((_bG R W).f 0) (_Q R W 0)
 rw [_aB R W (e.symm c)]
 have h:(_bG R W).f 0 (e.symm c)=c:=e.apply_symm_apply c
 rw [h]
lemma _J (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (W:Set X) (x:(_bI R W).toCpx.obj 0) (hx:x ∈ (_bI R W).toCpx.Z 0) :
   _cZ R W ((LinearEquiv.ofBijective ((_bG R W).mapH 0)
     (_p R W 0)).symm ((_bI R W).toCpx.mkH 0 x hx))=aug R X x.1:=by
 let e:=LinearEquiv.ofBijective ((_bG R W).f 0) (_Q R W 0)
 have h1:(_bG R W).mapH 0 ((SingCpx R W).mkH 0 (e.symm x) trivial) =
     (_bI R W).toCpx.mkH 0 x hx :=
   congrArg (fun z=>(_bI R W).toCpx.mkH 0 z trivial) (e.apply_symm_apply x)
 have h2:(LinearEquiv.ofBijective ((_bG R W).mapH 0)
     (_p R W 0)).symm ((_bI R W).toCpx.mkH 0 x hx) =
     (SingCpx R W).mkH 0 (e.symm x) trivial:=by
   apply (LinearEquiv.ofBijective _ (_p R W 0)).injective
   exact (LinearEquiv.apply_symm_apply _ _).trans h1.symm
 exact (congrArg (_cZ R W) h2).trans ((_ci R W _ trivial).trans (_S R W x))
noncomputable def _a3 (d : ℕ) (K:Set (EuclideanSpace ℝ (Fin (d+1))))
   (x₀ : EuclideanSpace ℝ (Fin (d+1))) (R : ℝ) (hR:0 < R) (hKR:K ⊆ Metric.ball x₀ R) :
   C(_cH d,(Kᶜ : Set (EuclideanSpace ℝ (Fin (d+1))))) :=
 ⟨fun u=>⟨x₀ + R • u.1,fun hmem=>by
   have hlt:=Metric.mem_ball.mp (hKR hmem)
   rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hR.le] at hlt
   have hu1 : ‖u.1‖ = 1:=by simpa [Metric.mem_sphere] using u.2
   rw [hu1,mul_one] at hlt;exact lt_irrefl R hlt⟩,
   Continuous.subtype_mk (continuous_const.add (continuous_subtype_val.const_smul R)) _⟩
noncomputable def _ap (d : ℕ) (K:Set (EuclideanSpace ℝ (Fin (d+1))))
   (_hKc:IsCompact K) (hKconv:Convex ℝ K) (x₀ : EuclideanSpace ℝ (Fin (d+1))) (hx₀ : x₀ ∈ K)
   (R : ℝ) (hR:0 < R) (hKR:K ⊆ Metric.ball x₀ R) :
   ContinuousMap.HomotopyEquiv (Kᶜ : Set (EuclideanSpace ℝ (Fin (d+1)))) (_cH d):=by
 have hne:∀ y:(Kᶜ : Set (EuclideanSpace ℝ (Fin (d+1)))),y.1 - x₀ ≠ 0:=by
   intro y h0;exact y.2 (sub_eq_zero.mp h0 ▸ hx₀)
 have hnp:∀ y:(Kᶜ : Set (EuclideanSpace ℝ (Fin (d+1)))),0 < ‖y.1 - x₀‖ :=
   fun y=>norm_pos_iff.mpr (hne y)
 let r:C((Kᶜ : Set (EuclideanSpace ℝ (Fin (d+1)))),_cH d) :=
   ⟨fun y=>⟨‖y.1 - x₀‖⁻¹ • (y.1 - x₀),by
     rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_inv,norm_norm]
     exact inv_mul_cancel₀ (hnp y).ne'⟩,
     (((continuous_subtype_val.sub continuous_const).norm.inv₀ (fun y=>(hnp y).ne')).smul
       (continuous_subtype_val.sub continuous_const)).subtype_mk
       (fun y=>by
         rw [Metric.mem_sphere,dist_zero_right]
         change ‖‖y.1 - x₀‖⁻¹ • (y.1 - x₀)‖ = 1
         rw [norm_smul,norm_inv,norm_norm]
         exact inv_mul_cancel₀ (hnp y).ne')⟩
 let j:=_a3 d K x₀ R hR hKR
 have hmem_compl:∀ (t:unitInterval) (y:(Kᶜ : Set (EuclideanSpace ℝ (Fin (d+1))))),
     x₀ + ((t : ℝ)+(1 - (t : ℝ)) * (R / ‖y.1 - x₀‖)) • (y.1 - x₀) ∈ Kᶜ := by
   intro t y hmem
   set s:=(t : ℝ)+(1 - (t : ℝ)) * (R / ‖y.1 - x₀‖)
   by_cases hge:R ≤ ‖y.1 - x₀‖
   · have hlt:=Metric.mem_ball.mp (hKR hmem)
     rw [dist_eq_norm,add_sub_cancel_left,norm_smul] at hlt
     have hs_pos:0 ≤ s:=by
       dsimp [s];have:=t.2.1;have:=t.2.2;positivity
     rw [Real.norm_of_nonneg hs_pos] at hlt
     have hs_mul:s * ‖y.1 - x₀‖ = (t : ℝ) * ‖y.1 - x₀‖ + (1 - (t : ℝ)) * R:=by
       dsimp [s];rw [add_mul,mul_assoc,div_mul_cancel₀ _ (hnp y).ne']
     rw [hs_mul] at hlt
     nlinarith [t.2.1,t.2.2]
   · push Not at hge
     have hs_ge1:1 ≤ s:=by
       dsimp [s]
       have hratio:1 < R / ‖y.1 - x₀‖ := (one_lt_div (hnp y)).mpr hge
       nlinarith [t.2.1,t.2.2]
     have hs_pos:0 < s:=lt_of_lt_of_le zero_lt_one hs_ge1
     have hinv_le1:s⁻¹ ≤ 1:=inv_le_one_of_one_le₀ hs_ge1
     have hcomb:(1 - s⁻¹) • x₀ + s⁻¹ • (x₀ + s • (y.1 - x₀)) ∈ K :=
       hKconv hx₀ hmem (by linarith) (inv_nonneg.mpr hs_pos.le) (by ring)
     have heq:(1 - s⁻¹) • x₀ + s⁻¹ • (x₀ + s • (y.1 - x₀))=y.1:=by
       rw [smul_add,smul_smul,inv_mul_cancel₀ hs_pos.ne',one_smul,
           ← add_assoc,← add_smul,sub_add_cancel,one_smul,add_sub_cancel]
     exact y.2 (heq ▸ hcomb)
 exact {
   toFun:=r
   invFun:=j
   left_inv := ⟨{
     toFun:=fun ty =>
       ⟨x₀ + ((ty.1 : ℝ)+(1 - (ty.1 : ℝ)) * (R / ‖ty.2.1 - x₀‖)) • (ty.2.1 - x₀),
        hmem_compl ty.1 ty.2⟩
     continuous_toFun :=
       (continuous_const.add
         (((continuous_subtype_val.comp continuous_fst).add
           ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
             (continuous_const.div
               ((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm
               (fun ty=>(hnp ty.2).ne')))).smul
           ((continuous_subtype_val.comp continuous_snd).sub continuous_const))).subtype_mk _
     map_zero_left:=fun y=>Subtype.ext (by
       simp [j,_a3,r,div_eq_mul_inv,smul_smul])
     map_one_left:=fun y=>Subtype.ext (by simp) }⟩
   right_inv:=by
     have:r.comp j=ContinuousMap.id _:=by
       ext u i
       change (‖(x₀ + R • u.1) - x₀‖⁻¹ • ((x₀ + R • u.1) - x₀)) i=u.1 i
       have hu1 : ‖u.1‖ = 1:=by simpa [Metric.mem_sphere] using u.2
       rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hR.le,hu1,mul_one,
           smul_smul,inv_mul_cancel₀ hR.ne',one_smul]
     exact this ▸ ContinuousMap.Homotopic.refl _ }
lemma _l (d : ℕ) (K:Set (EuclideanSpace ℝ (Fin (d+1))))
   (hKc:IsCompact K) (hKconv:Convex ℝ K) (x₀ : EuclideanSpace ℝ (Fin (d+1))) (hx₀ : x₀ ∈ K)
   (R : ℝ) (hR:0 < R) (hKR:K ⊆ Metric.ball x₀ R) (u:_cH d) :
   ((_ap d K hKc hKconv x₀ hx₀ R hR hKR).invFun u).1=x₀ + R • u.1:=rfl
lemma _j (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A B:Set X) (hA:IsOpen A) (hB:IsOpen B) :
   let 𝒰 : Bool → Set X:=fun b=>if b then A else B
   let f:Cpx.Hom (_bQ R 𝒰).toCpx (_bI R (A ∪ B)).toCpx :=
     { f := fun p =>
         { toFun := fun ⟨c, hc⟩ => ⟨c, fun σ hσ => by
             rcases hc σ hσ with ⟨b,hb⟩
             cases b
             · exact le_trans hb _sUR
             · exact le_trans hb _sUL⟩
           map_add':=fun _ _=>rfl
           map_smul':=fun _ _=>rfl }
       comm:=fun _ _=>rfl }
   Cpx.QuasiIso f:=by
 intro 𝒰 f m
 let 𝒱 : Bool → Set (A ∪ B:Set X):=fun b =>
   if b then {x | (x : X) ∈ A} else {x | (x : X) ∈ B}
 have hopen:∀ b,IsOpen (𝒱 b):=fun b=>by
   cases b
   · exact hB.preimage continuous_subtype_val
   · exact hA.preimage continuous_subtype_val
 have hcov:∀ x:(A ∪ B:Set X),∃ b,x ∈ 𝒱 b:=fun x=>by
   rcases x.2 with hx | hx
   · exact ⟨true,hx⟩
   · exact ⟨false,hx⟩
 have hq:Cpx.QuasiIso (_bQ R 𝒱).incl :=
   _4 R 𝒱 hopen hcov
 let e1:Cpx.Hom (_bQ R 𝒱).toCpx (_bQ R 𝒰).toCpx :=
   { f := fun p =>
       { toFun := fun ⟨c, hc⟩ =>
           ⟨Finsupp.lmapDomain R R (Sing.map (_bR (A ∪ B))) c,fun τ hτ => by
             classical
             have hτs : τ ∈ (Finsupp.mapDomain (Sing.map (_bR (A ∪ B))) c).support :=
               Finsupp.mem_support_iff.mpr hτ
             rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτs) with ⟨σ,hσ,rfl⟩
             rcases hc σ (_fMS hσ) with ⟨b,hb⟩
             refine ⟨b,?_⟩
             rintro _ ⟨t,rfl⟩
             cases b <;> exact hb ⟨t,rfl⟩⟩
         map_add':=fun x y=>Subtype.ext (map_add _ x.1 y.1)
         map_smul':=fun r x=>Subtype.ext (map_smul _ r x.1) }
     comm:=fun p x=>Subtype.ext ((SingCpx.map R (_bR (A ∪ B))).comm p x.1) }
 have he1_bij:∀ p,Function.Bijective (e1.f p):=fun p=>by
   classical
   have hinj:Function.Injective (Sing.map (_bR (A ∪ B)) (p:=p)):=fun s1 s2 hs=>by
     ext t;exact congrArg (fun g:Sing p X=>g t) hs
   constructor
   · intro x y h
     have hv:Finsupp.lmapDomain R R (Sing.map (_bR (A ∪ B))) (x.1 - y.1)=0:=by
       rw [map_sub];exact sub_eq_zero.mpr (congrArg Subtype.val h)
     refine Subtype.ext (sub_eq_zero.mp (by
       ext σ;have:=congrArg (fun f:Sing p X →₀ R=>f (Sing.map (_bR (A ∪ B)) σ)) hv
       simpa [Finsupp.lmapDomain_apply,Finsupp.mapDomain_apply hinj] using this))
   · intro ⟨c,hc⟩
     have hc':c ∈ _ch R (A ∪ B) p:=fun σ hσ => by
       rcases hc σ hσ with ⟨b,hb⟩
       cases b
       · exact le_trans hb _sUR
       · exact le_trans hb _sUL
     rcases (_Q R (A ∪ B) p).2 ⟨c,hc'⟩ with ⟨c',hc'_eq⟩
     have hc'_val:Finsupp.lmapDomain R R (Sing.map (_bR (A ∪ B))) c'=c :=
       congrArg Subtype.val hc'_eq
     have hc'_small:c' ∈ _cq R 𝒱 p:=fun σ hσ => by
       have hmem:c (Sing.map (_bR (A ∪ B)) σ) ≠ 0:=by
         rw [← hc'_val,Finsupp.lmapDomain_apply,Finsupp.mapDomain_apply hinj];exact hσ
       rcases hc _ hmem with ⟨b,hb⟩
       exact ⟨b,by rintro _ ⟨t,rfl⟩;cases b <;> exact hb ⟨t,rfl⟩⟩
     exact ⟨⟨c',hc'_small⟩,Subtype.ext hc'_val⟩
 have he1_q:Cpx.QuasiIso e1:=_k e1 he1_bij
 have hcomp_eq:Cpx.Hom.comp f e1=Cpx.Hom.comp (_bG R (A ∪ B)) (_bQ R 𝒱).incl:=by
   apply Cpx.Hom.ext;funext p;apply LinearMap.ext;intro x;rfl
 have hcomp_q:Cpx.QuasiIso (Cpx.Hom.comp f e1):=by
   rw [hcomp_eq];intro n
   rw [Cpx.Hom.mapH_comp]
   exact (_p R (A ∪ B) n).comp (hq n)
 have hfe1:Function.Bijective (f.mapH m ∘ e1.mapH m):=by
   change Function.Bijective ((f.mapH m).comp (e1.mapH m))
   rw [← Cpx.Hom.mapH_comp];exact hcomp_q m
 exact ⟨fun a b hab=>by
     rcases (he1_q m).2 a with ⟨a',rfl⟩
     rcases (he1_q m).2 b with ⟨b',rfl⟩
     exact congrArg (e1.mapH m) (hfe1.1 hab),
   fun c=>let ⟨x,hx⟩:=hfe1.2 c;⟨e1.mapH m x,hx⟩⟩
noncomputable def _aY (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A B:Set X):Cpx.Hom (_aX R A B) (RelCpx R X (A ∪ B)) where
 f p:=Submodule.mapQ _ _ LinearMap.id (fun _ hc σ hσ => by
   rcases hc σ hσ with ⟨b,hb⟩
   cases b
   · exact le_trans hb _sUR
   · exact le_trans hb _sUL)
 comm p x:=by refine Quotient.inductionOn' x fun _=>rfl
lemma _D (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   (A B:Set X) (hA:IsOpen A) (hB:IsOpen B) :
   Cpx.QuasiIso (_aY R A B):=by
 let 𝒰 : Bool → Set X:=fun b=>if b then A else B
 let f:Cpx.Hom (_bQ R 𝒰).toCpx (_bI R (A ∪ B)).toCpx :=
   { f := fun p =>
       { toFun := fun ⟨c, hc⟩ => ⟨c, fun σ hσ => by
           rcases hc σ hσ with ⟨b,hb⟩
           cases b
           · exact le_trans hb _sUR
           · exact le_trans hb _sUL⟩
         map_add':=fun _ _=>rfl
         map_smul':=fun _ _=>rfl }
     comm:=fun _ _=>rfl }
 exact _aL (_bQ R 𝒰).ses (_bI R (A ∪ B)).ses
   f (Cpx.Hom.id _) (_aY R A B)
   (fun _ _=>rfl)
   (fun _ _=>rfl)
   (_j R A B hA hB)
   (fun n=>by rw [Cpx.Hom.mapH_id];exact Function.bijective_id)
lemma _f {k : Type} [Field k] {X : Type} [TopologicalSpace X]
   (A B:Set X) (hA:IsOpen A) (hB:IsOpen B) (i : ℕ)
   [Subsingleton (RelH k i X A)] [Subsingleton (RelH k i X B)]
   [Subsingleton (RelH k (i+1) X (A ∪ B))] :
   Subsingleton (RelH k i X (A ∩ B)):=by
 let S:=_b1 k A B
 have hC:Subsingleton ((_aX k A B).H (i+1)) :=
   (LinearEquiv.ofBijective _ (_D k A B hA hB (i+1))).toEquiv.subsingleton_congr.mpr
     inferInstance
 have hB_sub:Subsingleton ((_b0 k A B).H i):=by
   refine subsingleton_iff.mpr fun a b => ?_
   induction a using Cpx.H_ind with | h x hx =>
   induction b using Cpx.H_ind with | h y hy =>
   have hx1:x.1 ∈ (RelCpx k X A).Z i:=by cases i <;> [exact trivial;exact congrArg Prod.fst hx]
   have hx2:x.2 ∈ (RelCpx k X B).Z i:=by cases i <;> [exact trivial;exact congrArg Prod.snd hx]
   have hy1:y.1 ∈ (RelCpx k X A).Z i:=by cases i <;> [exact trivial;exact congrArg Prod.fst hy]
   have hy2:y.2 ∈ (RelCpx k X B).Z i:=by cases i <;> [exact trivial;exact congrArg Prod.snd hy]
   have h1:(RelCpx k X A).mkH i x.1 hx1=(RelCpx k X A).mkH i y.1 hy1:=Subsingleton.elim _ _
   have h2:(RelCpx k X B).mkH i x.2 hx2=(RelCpx k X B).mkH i y.2 hy2:=Subsingleton.elim _ _
   have h1':x.1 - y.1 ∈ (RelCpx k X A).B i:=(Cpx.mkH_eq_mkH_iff (RelCpx k X A) i x.1 y.1 hx1 hy1).mp h1
   have h2':x.2 - y.2 ∈ (RelCpx k X B).B i:=(Cpx.mkH_eq_mkH_iff (RelCpx k X B) i x.2 y.2 hx2 hy2).mp h2
   rw [Cpx.mkH_eq_mkH_iff]
   rcases h1' with ⟨w1,hw1⟩;rcases h2' with ⟨w2,hw2⟩
   exact ⟨(w1,w2),Prod.ext hw1 hw2⟩
 exact Cpx.subsingleton_of_exact (S.delta i) (S.i.mapH i) (S.exact_A i)
noncomputable def _cp (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   {A B : Set X} (hAB : A ⊆ B) (i : ℕ) : RelH R i X A →ₗ[R] RelH R i X B :=
 (show Cpx.Hom (RelCpx R X A) (RelCpx R X B) from
   { f := fun p => Submodule.mapQ _ _ LinearMap.id (fun _ hc σ hσ => le_trans (hc σ hσ) hAB)
     comm:=fun _ x=>by refine Quotient.inductionOn' x fun _=>rfl }).mapH i
lemma _bp (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
   {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C) (i : ℕ) :
   (_cp R hBC i).comp (_cp R hAB i)=_cp R (le_trans hAB hBC) i:=by
 dsimp [_cp];rw [← Cpx.Hom.mapH_comp];congr 1;apply Cpx.Hom.ext;funext p;apply LinearMap.ext;intro x
 refine Quotient.inductionOn' x fun _=>rfl
lemma _5 (k:Type) [Field k] :
   Nonempty (SingH k 0 (_cH 0) ≃ₗ[k] (k × k)) ∧
   ∀ i : ℕ,0 < i → Subsingleton (SingH k i (_cH 0)):=by
 let pPos:_cH 0:=⟨EuclideanSpace.single 0 1,by simp⟩
 let pNeg:_cH 0:=⟨EuclideanSpace.single 0 (-1),by simp⟩
 have hdisj:∀ (x:_cH 0),x=pPos ∨ x=pNeg:=by
   intro x
   have hx1 : ‖x.1‖ = 1:=by simpa [Metric.mem_sphere] using x.2
   have hsq:(x.1 0) ^ 2=1:=by
     have:=congrArg (· ^ 2) hx1
     rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_one,one_pow] at this
     simpa using this
   rcases sq_eq_one_iff.mp hsq with h | h
   · left;ext j;fin_cases j;simp [pPos,h]
   · right;ext j;fin_cases j;simp [pNeg,h]
 have hne:pPos ≠ pNeg:=by
   intro h;have:=congrArg (fun x:_cH 0=>x.1 0) h;simp [pPos,pNeg] at this;norm_num at this
 have hconst:∀ (p : ℕ) (σ : Sing p (_cH 0)),
     σ = ContinuousMap.const _ pPos ∨ σ = ContinuousMap.const _ pNeg:=by
   intro p σ
   let t0:_cW p:=⟨Pi.single 0 1,single_mem_stdSimplex ℝ 0⟩
   have hconn:IsPreconnected (Set.range σ):=by
     rw [← Set.image_univ];exact isPreconnected_univ.image σ σ.continuous.continuousOn
   have hEq:∀ t,σ t = σ t0:=fun t=>by
     by_contra hne_t
     have hU : IsOpen {x : _cH 0 | 0 < x.1 0} :=
       isOpen_lt continuous_const ((EuclideanSpace.proj 0).continuous.comp continuous_subtype_val)
     have hV : IsOpen {x : _cH 0 | x.1 0 < 0} :=
       isOpen_lt ((EuclideanSpace.proj 0).continuous.comp continuous_subtype_val) continuous_const
     have hcov : Set.range σ ⊆ {x : _cH 0 | 0 < x.1 0} ∪ {x : _cH 0 | x.1 0 < 0} := by
       intro x _;rcases hdisj x with rfl | rfl
       · exact Or.inl (by simp [pPos])
       · exact Or.inr (by simp [pNeg])
     rcases hdisj (σ t) with ht | ht <;> rcases hdisj (σ t0) with ht0 | ht0
     · exact hne_t (ht.trans ht0.symm)
     · rcases hconn _ _ hU hV hcov ⟨σ t,⟨t,rfl⟩,by rw [ht];simp [pPos]⟩
         ⟨σ t0,⟨t0,rfl⟩,by rw [ht0];simp [pNeg]⟩ with ⟨z,_,hz1,hz2⟩
       exact lt_irrefl (0 : ℝ) (lt_trans (Set.mem_setOf.mp hz1) (Set.mem_setOf.mp hz2))
     · rcases hconn _ _ hU hV hcov ⟨σ t0,⟨t0,rfl⟩,by rw [ht0];simp [pPos]⟩
         ⟨σ t,⟨t,rfl⟩,by rw [ht];simp [pNeg]⟩ with ⟨z,_,hz1,hz2⟩
       exact lt_irrefl (0 : ℝ) (lt_trans (Set.mem_setOf.mp hz1) (Set.mem_setOf.mp hz2))
     · exact hne_t (ht.trans ht0.symm)
   rcases hdisj (σ t0) with h | h
   · left;ext t j;exact congrArg (fun x:_cH 0=>x.1 j) ((hEq t).trans h)
   · right;ext t j;exact congrArg (fun x:_cH 0=>x.1 j) ((hEq t).trans h)
 let σPos (p : ℕ):Sing p (_cH 0):=ContinuousMap.const _ pPos
 let σNeg (p : ℕ):Sing p (_cH 0):=ContinuousMap.const _ pNeg
 have hface_pos:∀ p i,(σPos (p+1)).face i = σPos p:=fun _ _=>by ext;rfl
 have hface_neg:∀ p i,(σNeg (p+1)).face i = σNeg p:=fun _ _=>by ext;rfl
 have hd_pos:∀ p (r:k),_cU k (_cH 0) p (Finsupp.single (σPos (p+1)) r) =
     (∑ i:Fin (p+2),(-1:k) ^ i.val) • Finsupp.single (σPos p) r:=by
   intro p r
   have hsm:Finsupp.single (σPos (p+1)) r=r • Finsupp.single (σPos (p+1)) (1:k):=by
     rw [Finsupp.smul_single,smul_eq_mul,mul_one]
   rw [hsm,map_smul,_bF]
   simp_rw [hface_pos]
   rw [← Finset.sum_smul,smul_comm,Finsupp.smul_single,smul_eq_mul,mul_one]
 have hd_neg:∀ p (r:k),_cU k (_cH 0) p (Finsupp.single (σNeg (p+1)) r) =
     (∑ i:Fin (p+2),(-1:k) ^ i.val) • Finsupp.single (σNeg p) r:=by
   intro p r
   have hsm:Finsupp.single (σNeg (p+1)) r=r • Finsupp.single (σNeg (p+1)) (1:k):=by
     rw [Finsupp.smul_single,smul_eq_mul,mul_one]
   rw [hsm,map_smul,_bF]
   simp_rw [hface_neg]
   rw [← Finset.sum_smul,smul_comm,Finsupp.smul_single,smul_eq_mul,mul_one]
 have hpn:∀ p,σPos p ≠ σNeg p:=fun p h =>
   hne (congrArg (fun f:Sing p (_cH 0)=>f ⟨Pi.single 0 1,single_mem_stdSimplex ℝ 0⟩) h)
 have hsplit:∀ p (c:Sing p (_cH 0) →₀ k),
     c=Finsupp.single (σPos p) (c (σPos p))+Finsupp.single (σNeg p) (c (σNeg p)):=by
   intro p c
   classical
   ext τ
   rcases hconst p τ with rfl | rfl
   · change c (σPos p)=Finsupp.single (σPos p) (c (σPos p)) (σPos p) +
       Finsupp.single (σNeg p) (c (σNeg p)) (σPos p)
     rw [Finsupp.single_eq_same,Finsupp.single_eq_of_ne (hpn p),add_zero]
   · change c (σNeg p)=Finsupp.single (σPos p) (c (σPos p)) (σNeg p) +
       Finsupp.single (σNeg p) (c (σNeg p)) (σNeg p)
     exact (zero_add (c (σNeg p))).symm.trans
       (congrArg₂ (· + ·) (Finsupp.single_eq_of_ne (hpn p).symm).symm Finsupp.single_eq_same.symm)
 have hsum_even:∀ m : ℕ,∑ i:Fin (2 * m+3),(-1:k) ^ i.val=1:=by
   intro m;induction m with
   | zero=>simp [Fin.sum_univ_three]
   | succ m ih =>
     rw [show 2 * (m+1)+3=(2 * m+3)+2 by omega,Fin.sum_univ_castSucc,
       Fin.sum_univ_castSucc]
     simp only [Fin.val_castSucc]
     have h1:(-1:k) ^ (Fin.last (2 * m+3)).val = -1:=by
       simp only [Fin.val_last]
       rw [show 2 * m+3=2 * (m+1)+1 by omega,pow_succ,pow_mul,neg_one_sq,one_pow,one_mul]
     have h2:(-1:k) ^ (Fin.last (2 * m+4)).val=1:=by
       simp only [Fin.val_last]
       rw [show 2 * m+4=2 * (m+2) by omega,pow_mul,neg_one_sq,one_pow]
     rw [ih,h1,h2];ring
 constructor
 ·
   let eval:SingH k 0 (_cH 0) →ₗ[k] (k × k) :=
     Submodule.liftQ _
       { toFun := fun c => (c.1 (σPos 0), c.1 (σNeg 0))
         map_add':=fun _ _=>rfl
         map_smul':=fun _ _=>rfl }
       (by
         rintro ⟨c,_⟩ ⟨w,hw⟩
         have h0:∑ i:Fin 2,(-1:k) ^ i.val=0:=by rw [Fin.sum_univ_two];norm_num
         have hd0:_cU k (_cH 0) 0 w=0:=by
           rw [hsplit 1 w,map_add,hd_pos,hd_neg,h0,zero_smul,zero_smul,add_zero]
         have hc0:c=0:=hw.symm.trans hd0
         exact Prod.ext (by change c (σPos 0) = 0; rw [hc0]; rfl) (by change c (σNeg 0) = 0; rw [hc0]; rfl))
   refine ⟨LinearEquiv.ofBijective eval ⟨?_,?_⟩⟩
   · intro a b hab
     induction a using Cpx.H_ind with | h x hx =>
     induction b using Cpx.H_ind with | h y hy =>
     rw [Cpx.mkH_eq_mkH_iff]
     have h1:x (σPos 0)=y (σPos 0):=congrArg Prod.fst hab
     have h2:x (σNeg 0)=y (σNeg 0):=congrArg Prod.snd hab
     have hxy:x=y:=by rw [hsplit 0 x,hsplit 0 y,h1,h2]
     exact ⟨0, by change _cU k (_cH 0) 0 0 = x - y; rw [map_zero, hxy, sub_self]⟩
   · rintro ⟨a,b⟩
     exact ⟨(SingCpx k (_cH 0)).mkH 0 (Finsupp.single (σPos 0) a+Finsupp.single (σNeg 0) b) trivial,
       Prod.ext
         (by change (Finsupp.single (σPos 0) a + Finsupp.single (σNeg 0) b) (σPos 0) = a
             rw [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne (hpn 0),add_zero])
         (by change (Finsupp.single (σPos 0) a + Finsupp.single (σNeg 0) b) (σNeg 0) = b
             rw [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne (hpn 0).symm,zero_add])⟩
 ·
   intro i hi;cases i with
   | zero=>omega
   | succ m =>
     refine subsingleton_iff.mpr fun a b => ?_
     induction a using Cpx.H_ind with | h x hx =>
     induction b using Cpx.H_ind with | h y hy =>
     rw [Cpx.mkH_eq_mkH_iff]
     set c:Sing (m+1) (_cH 0) →₀ k:=x - y
     have hcZ:_cU k (_cH 0) m c=0:=(SingCpx k (_cH 0)).Z (m+1) |>.sub_mem hx hy
     by_cases hev:Even m
     · have hsum:∑ i:Fin (m+3),(-1:k) ^ i.val=1:=by
         rcases hev with ⟨r,rfl⟩;rw [← two_mul];exact hsum_even r
       refine ⟨Finsupp.single (σPos (m+2)) (c (σPos (m+1))) +
               Finsupp.single (σNeg (m+2)) (c (σNeg (m+1))),?_⟩
       change _cU k (_cH 0) (m+1) _=c
       rw [map_add,hd_pos,hd_neg,hsum,one_smul,one_smul,← hsplit (m+1) c]
     · have hodd:Odd m:=Nat.not_even_iff_odd.mp hev
       have hsum:∑ i:Fin (m+2),(-1:k) ^ i.val=1:=by
         rcases hodd with ⟨r,rfl⟩
         simpa [show 2 * r+1+2=2 * r+3 by omega] using hsum_even r
       rw [hsplit (m+1) c,map_add,hd_pos,hd_neg,hsum,one_smul,one_smul] at hcZ
       have hr1:c (σPos (m+1))=0:=by
         simpa [hpn m] using congrArg (fun f:Sing m (_cH 0) →₀ k=>f (σPos m)) hcZ
       have hr2:c (σNeg (m+1))=0:=by
         simpa [(hpn m).symm] using congrArg (fun f:Sing m (_cH 0) →₀ k=>f (σNeg m)) hcZ
       have hc0:c=0:=by rw [hsplit (m+1) c,hr1,hr2];simp
       exact ⟨0, by change _cU k (_cH 0) (m + 1) 0 = c; rw [map_zero, hc0]⟩
lemma _ak (k : Type) [Field k] {X : Type} [TopologicalSpace X]
   (U V:Set X) (hU:IsOpen U) (hV:IsOpen V) (hUV:U ∪ V=Set.univ) :
   let incl:Cpx.Hom (_bQ k (fun b:Bool=>if b then U else V)).toCpx (SingCpx k X) :=
     (_bQ k (fun b:Bool=>if b then U else V)).incl
   Cpx.QuasiIso incl :=
 _4 k (fun b:Bool=>if b then U else V)
   (fun b=>by cases b <;> assumption)
   (fun x=>by
     have:x ∈ U ∪ V:=by rw [hUV];trivial
     rcases this with hx | hx
     · exact ⟨true,hx⟩
     · exact ⟨false,hx⟩)
theorem _ae (k:Type) [Field k] :
   ∀ d : ℕ,
     (∀ i : ℕ,0 < i → i ≠ d → Subsingleton (SingH k i (_cH d))) ∧
     (1 ≤ d → Nonempty (SingH k d (_cH d) ≃ₗ[k] k))
 | 0=>⟨fun i hi _=>(_5 k).2 i hi,fun h=>by omega⟩
 | d+1=>by
   let U:Set (_cH (d+1)):=_b4 d
   let V:Set (_cH (d+1)):=_b3 d
   have hUo:IsOpen U:=isClosed_singleton.isOpen_compl.preimage continuous_subtype_val
   have hVo:IsOpen V:=isClosed_singleton.isOpen_compl.preimage continuous_subtype_val
   have hUV:U ∪ V=Set.univ:=by
     ext x;constructor
     · intro _;trivial
     · intro _;by_cases h:x.1=_cg d
       · right;intro hn
         have:=congrArg (fun v:EuclideanSpace ℝ (Fin (d+2))=>v (Fin.last (d+1))) (h.symm.trans hn)
         simp [_cg,_ca] at this;norm_num at this
       · left;exact h
   haveI:=_G d
   haveI:=_F d
   have hq_small:=_ak k U V hUo hVo hUV
   let S:=_cR k U V
   have eUV:SingH k (d) (U ∩ V:Set (_cH (d+1))) ≃ₗ[k] SingH k d (_cH d) :=
     SingH.ofHomotopyEquiv k d (_bi d)
   have hSub_prod:∀ i,0 < i → Subsingleton ((_cB k U V).H i):=fun i hi=>by
     haveI h1:Subsingleton (SingH k i U):=_b k i U hi
     haveI h2:Subsingleton (SingH k i V):=_b k i V hi
     haveI h1':Subsingleton ((_bI k U).toCpx.H i) :=
       (LinearEquiv.ofBijective _ (_p k U i)).symm.toEquiv.subsingleton_congr.mpr h1
     haveI h2':Subsingleton ((_bI k V).toCpx.H i) :=
       (LinearEquiv.ofBijective _ (_p k V i)).symm.toEquiv.subsingleton_congr.mpr h2
     refine subsingleton_iff.mpr fun a b => ?_
     induction a using Cpx.H_ind with | h x hx =>
     induction b using Cpx.H_ind with | h y hy =>
     have hx1:x.1 ∈ (_bI k U).toCpx.Z i:=by cases i <;> [exact trivial;exact congrArg Prod.fst hx]
     have hx2:x.2 ∈ (_bI k V).toCpx.Z i:=by cases i <;> [exact trivial;exact congrArg Prod.snd hx]
     have hy1:y.1 ∈ (_bI k U).toCpx.Z i:=by cases i <;> [exact trivial;exact congrArg Prod.fst hy]
     have hy2:y.2 ∈ (_bI k V).toCpx.Z i:=by cases i <;> [exact trivial;exact congrArg Prod.snd hy]
     have h1e:=(Cpx.mkH_eq_mkH_iff _ _ _ _ _ _).mp (Subsingleton.elim ((_bI k U).toCpx.mkH i x.1 hx1) ((_bI k U).toCpx.mkH i y.1 hy1))
     have h2e:=(Cpx.mkH_eq_mkH_iff _ _ _ _ _ _).mp (Subsingleton.elim ((_bI k V).toCpx.mkH i x.2 hx2) ((_bI k V).toCpx.mkH i y.2 hy2))
     rw [Cpx.mkH_eq_mkH_iff];rcases h1e with ⟨w1,hw1⟩;rcases h2e with ⟨w2,hw2⟩
     exact ⟨(w1,w2),Prod.ext hw1 hw2⟩
   let iso_sub:∀ (W:Set (_cH (d+1))) (i : ℕ),
       (_bI k W).toCpx.H i ≃ₗ[k] SingH k i W:=fun W i =>
     (LinearEquiv.ofBijective _ (_p k W i)).symm
   have hIso_sub:∀ (W:Set (_cH (d+1))) (i : ℕ),
       Nonempty ((_bI k W).toCpx.H i ≃ₗ[k] SingH k i W):=fun W i=>⟨iso_sub W i⟩
   have hsmall_equiv:∀ i,(_bQ k (fun b:Bool=>if b then U else V)).toCpx.H i ≃ₗ[k]
       SingH k i (_cH (d+1)):=fun i=>LinearEquiv.ofBijective _ (hq_small i)
   have hIH:=_ae k d
   constructor
   · intro i hi hne
     haveI hB:=hSub_prod i hi
     cases i with
     | zero=>omega
     | succ m =>
       have hm_ne:m ≠ d:=by omega
       cases m with
       | zero =>
         have hd1:1 ≤ d:=by omega
         haveI:PathConnectedSpace (_cH d):=by
           cases d with | zero=>omega | succ e=>exact _g e
         have hbij_UV:Function.Bijective (_cZ k (_cH d)):=(_b6 k (_cH d)).bijective
         have haug_inj:∀ a:(_bI k (U ∩ V)).toCpx.H 0,
             S.i.mapH 0 a=0 → a=0:=by
           intro a ha
           induction a using Cpx.H_ind with | h x hx =>
           rw [Cpx.Hom.mapH_mkH,Cpx.mkH_eq_zero_iff] at ha
           rcases ha with ⟨w,hw⟩
           have h1:(_bI k U).toCpx.d 0 w.1 =
               ⟨x.1,fun σ hσ => (x.2 σ hσ).trans _iSL⟩:=congrArg Prod.fst hw
           have haug0:aug k (_cH (d+1)) x.1=0:=by
             have:=congrArg (fun c:(_bI k U).toCpx.obj 0=>aug k (_cH (d+1)) c.1) h1
             rw [show aug k (_cH (d+1)) ((_bI k U).toCpx.d 0 w.1).1=0 from _bS k _ w.1.1] at this
             exact this.symm
           have hS_aug:_cZ k (_cH d) (SingH.ofHomotopyEquiv k 0 (_bi d)
               (iso_sub (U ∩ V) 0 ((_bI k (U ∩ V)).toCpx.mkH 0 x hx)))=0:=by
             change _cZ k (_cH d) (SingH.map k 0 (_bi d).toFun _)=0
             exact (_bw k (_bi d).toFun _).trans
               ((_J k (U ∩ V) x hx).trans haug0)
           have hzero:=hbij_UV.1 (hS_aug.trans (map_zero (_cZ k (_cH d))).symm)
           have hzero':iso_sub (U ∩ V) 0 ((_bI k (U ∩ V)).toCpx.mkH 0 x hx)=0 :=
             (SingH.ofHomotopyEquiv k 0 (_bi d)).injective (hzero.trans (map_zero _).symm)
           exact (iso_sub (U ∩ V) 0).injective (hzero'.trans (map_zero _).symm)
         refine (hsmall_equiv 1).symm.toEquiv.subsingleton_congr.mpr (subsingleton_iff.mpr fun a b => ?_)
         have hz:∀ z:(_bQ k (fun b:Bool=>if b then U else V)).toCpx.H 1,z=0:=fun z=>by
           have hdz:S.delta 0 z=0:=haug_inj _ (by
             change S.delta 0 z ∈ LinearMap.ker (S.i.mapH 0)
             rw [← S.exact_A 0];exact ⟨z,rfl⟩)
           have hzr:z ∈ LinearMap.range (S.p.mapH 1):=by rw [S.exact_C 0];exact hdz
           rcases hzr with ⟨w,rfl⟩
           rw [Subsingleton.elim w 0,map_zero]
         rw [hz a,hz b]
       | succ r =>
         haveI hs:Subsingleton (SingH k (r+1) (_cH d)):=hIH.1 (r+1) (by omega) hm_ne
         haveI hA:Subsingleton ((_bI k (U ∩ V)).toCpx.H (r+1)) :=
           (hIso_sub (U ∩ V) (r+1)).some.toEquiv.subsingleton_congr.mpr
             ((SingH.ofHomotopyEquiv k (r+1) (_bi d)).toEquiv.subsingleton_congr.mpr hs)
         exact (hsmall_equiv (r+2)).symm.toEquiv.subsingleton_congr.mpr
           (Cpx.subsingleton_of_exact (S.p.mapH (r+2)) (S.delta (r+1)) (S.exact_C (r+1)))
   · intro _
     cases d with
     | zero =>
       haveI hB1:Subsingleton ((_cB k U V).H 1):=hSub_prod 1 (by omega)
       have hδ_inj:Function.Injective (S.delta 0):=by
         rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
         intro c hc
         have hc':c ∈ LinearMap.range (S.p.mapH 1):=by rw [S.exact_C 0];exact hc
         rcases hc' with ⟨b,hb⟩
         rw [Subsingleton.elim b 0,map_zero] at hb;exact hb.symm
       have hS0:=(_5 k).1.some
       have haug_S0:∃ φ : (_bI k (U ∩ V)).toCpx.H 0 →ₗ[k] k,
           LinearMap.ker φ = LinearMap.ker (S.i.mapH 0) ∧ Function.Surjective φ := by
         let φ := (_cZ k (_cH 0)).comp ((SingH.ofHomotopyEquiv k 0 (_bi 0)).toLinearMap.comp
           (iso_sub (U ∩ V) 0).toLinearMap)
         refine ⟨φ,?_,?_⟩
         · ext z
           simp only [LinearMap.mem_ker]
           constructor
           · intro hφ
             induction z using Cpx.H_ind with | h x hx =>
             have hx_aug:aug k (_cH (0+1)) x.1=0:=by
               have h1 : φ ((_bI k (U ∩ V)).toCpx.mkH 0 x hx) =
                   aug k (_cH (0+1)) x.1:=by
                 change _cZ k (_cH 0) (SingH.map k 0 (_bi 0).toFun _)=_
                 exact (_bw k (_bi 0).toFun _).trans
                   (_J k (U ∩ V) x hx)
               exact h1.symm.trans hφ
             rw [Cpx.Hom.mapH_mkH,Cpx.mkH_eq_zero_iff]
             let eU:=LinearEquiv.ofBijective ((_bG k U).f 0) (_Q k U 0)
             let eV:=LinearEquiv.ofBijective ((_bG k V).f 0) (_Q k V 0)
             let xU:(_bI k U).toCpx.obj 0:=⟨x.1,fun σ hσ => (x.2 σ hσ).trans _iSL⟩
             let xV:(_bI k V).toCpx.obj 0:=⟨x.1,fun σ hσ => (x.2 σ hσ).trans _iSR⟩
             have hU0:_cZ k U ((SingCpx k U).mkH 0 (eU.symm xU) trivial)=0 :=
               (_ci k U (eU.symm xU) trivial).trans ((_S k U xU).trans hx_aug)
             have hV0:_cZ k V ((SingCpx k V).mkH 0 (eV.symm xV) trivial)=0 :=
               (_ci k V (eV.symm xV) trivial).trans ((_S k V xV).trans hx_aug)
             have hzU:(SingCpx k U).mkH 0 (eU.symm xU) trivial=0 :=
               (_b6 k U).injective (hU0.trans (map_zero (_cZ k U)).symm)
             have hzV:(SingCpx k V).mkH 0 (eV.symm xV) trivial=0 :=
               (_b6 k V).injective (hV0.trans (map_zero (_cZ k V)).symm)
             have hzU':eU.symm xU ∈ (SingCpx k U).B 0 :=
               (Cpx.mkH_eq_zero_iff (SingCpx k U) 0 (eU.symm xU) trivial).mp hzU
             have hzV':eV.symm xV ∈ (SingCpx k V).B 0 :=
               (Cpx.mkH_eq_zero_iff (SingCpx k V) 0 (eV.symm xV) trivial).mp hzV
             rcases hzU' with ⟨wU,hwU⟩;rcases hzV' with ⟨wV,hwV⟩
             refine ⟨((_bG k U).f 1 wU,(_bG k V).f 1 wV),?_⟩
             refine Prod.ext ?_ ?_
             · exact Subtype.ext (by
                 change _cU k (_cH (0+1)) 0 ((SingCpx.map k (_bR U)).f 1 wU)=x.1
                 rw [← (SingCpx.map k (_bR U)).comm 0 wU,hwU]
                 exact congrArg Subtype.val (eU.apply_symm_apply xU))
             · exact Subtype.ext (by
                 change _cU k (_cH (0+1)) 0 ((SingCpx.map k (_bR V)).f 1 wV)=x.1
                 rw [← (SingCpx.map k (_bR V)).comm 0 wV,hwV]
                 exact congrArg Subtype.val (eV.apply_symm_apply xV))
           · intro hi
             induction z using Cpx.H_ind with | h x hx =>
             rw [Cpx.Hom.mapH_mkH,Cpx.mkH_eq_zero_iff] at hi
             rcases hi with ⟨w,hw⟩
             have h1:(_bI k U).toCpx.d 0 w.1 =
                 ⟨x.1,fun σ hσ => (x.2 σ hσ).trans _iSL⟩:=congrArg Prod.fst hw
             have haug0:aug k (_cH (0+1)) x.1=0:=by
               have:=congrArg (fun c:(_bI k U).toCpx.obj 0=>aug k (_cH (0+1)) c.1) h1
               rw [show aug k (_cH (0+1)) ((_bI k U).toCpx.d 0 w.1).1=0 from _bS k _ w.1.1] at this
               exact this.symm
             change _cZ k (_cH 0) (SingH.map k 0 (_bi 0).toFun _)=0
             exact (_bw k (_bi 0).toFun _).trans
               ((_J k (U ∩ V) x hx).trans haug0)
         · intro r
           let p0:_cH 0:=⟨EuclideanSpace.single 0 1,by simp⟩
           let w:SingH k 0 (_cH 0):=(SingCpx k (_cH 0)).mkH 0 (Finsupp.single (ContinuousMap.const _ p0) r) trivial
           have hw:_cZ k (_cH 0) w=r :=
             (_ci k (_cH 0) _ trivial).trans (by
               change (Finsupp.linearCombination k (fun _:Sing 0 (_cH 0)=>(1:k)))
                 (Finsupp.single (ContinuousMap.const _ p0) r)=r
               rw [Finsupp.linearCombination_single,smul_eq_mul,mul_one])
           exact ⟨((iso_sub (U ∩ V) 0).trans (SingH.ofHomotopyEquiv k 0 (_bi 0))).symm w,by
             have h1:=((iso_sub (U ∩ V) 0).trans (SingH.ofHomotopyEquiv k 0 (_bi 0))).apply_symm_apply w
             exact (congrArg (_cZ k (_cH 0)) h1).trans hw⟩
       rcases haug_S0 with ⟨φ,hker,hsurj⟩
       haveI:Module.Finite k ((_bI k (U ∩ V)).toCpx.H 0) :=
         Module.Finite.equiv ((hIso_sub (U ∩ V) 0).some.trans
           ((SingH.ofHomotopyEquiv k 0 (_bi 0)).trans hS0)).symm
       have hfin_UV:Module.finrank k ((_bI k (U ∩ V)).toCpx.H 0)=2:=by
         rw [LinearEquiv.finrank_eq ((hIso_sub (U ∩ V) 0).some.trans
           ((SingH.ofHomotopyEquiv k 0 (_bi 0)).trans hS0)),Module.finrank_prod,
           Module.finrank_self]
       have hfin_ker:Module.finrank k (LinearMap.ker φ)=1:=by
         have hrn:=LinearMap.finrank_range_add_finrank_ker φ
         have hrg:LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
         rw [hrg,finrank_top,Module.finrank_self,hfin_UV] at hrn
         omega
       have hrange_eq:LinearMap.range (S.delta 0)=LinearMap.ker (S.i.mapH 0) :=
         S.exact_A 0
       haveI:Module.Finite k ((_bQ k (fun b:Bool=>if b then U else V)).toCpx.H 1) :=
         Module.Finite.of_injective (S.delta 0) hδ_inj
       haveI:Module.Finite k (SingH k 1 (_cH 1)) :=
         Module.Finite.equiv (hsmall_equiv 1)
       have hfin_S1:Module.finrank k (SingH k 1 (_cH 1))=1:=by
         rw [← LinearEquiv.finrank_eq (hsmall_equiv 1)]
         exact (LinearEquiv.ofInjective (S.delta 0) hδ_inj).finrank_eq.trans
           ((congrArg (fun M:Submodule k _=>Module.finrank k M) (hrange_eq.trans hker.symm)).trans hfin_ker)
       exact ⟨LinearEquiv.ofFinrankEq (SingH k 1 (_cH 1)) k (by rw [hfin_S1,Module.finrank_self])⟩
     | succ e =>
       haveI hB1:Subsingleton ((_cB k U V).H (e+2)):=hSub_prod (e+2) (by omega)
       haveI hB0:Subsingleton ((_cB k U V).H (e+1)):=hSub_prod (e+1) (by omega)
       have hbij:Function.Bijective (S.delta (e+1)):=by
         constructor
         · rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff];intro c hc
           have hc':c ∈ LinearMap.range (S.p.mapH (e+2)):=by rw [S.exact_C (e+1)];exact hc
           rcases hc' with ⟨b,hb⟩
           rw [Subsingleton.elim b 0,map_zero] at hb;exact hb.symm
         · intro a
           have ha:S.i.mapH (e+1) a=0:=Subsingleton.elim _ _
           exact by change a ∈ LinearMap.range (S.delta (e + 1)); rw [S.exact_A (e + 1)]; exact ha
       have hIH_e:=(_ae k (e+1)).2 (by omega)
       exact ⟨(hsmall_equiv (e+2)).symm.trans
         ((LinearEquiv.ofBijective (S.delta (e+1)) hbij).trans
         ((hIso_sub (U ∩ V) (e+1)).some.trans
         ((SingH.ofHomotopyEquiv k (e+1) (_bi (e+1))).trans hIH_e.some)))⟩
theorem _aS (k:Type) [Field k] (d : ℕ)
   (K:Set (EuclideanSpace ℝ (Fin (d+1))))
   (hKc:IsCompact K) (hKconv:Convex ℝ K) (hKne:K.Nonempty) :
   (∀ i : ℕ,i ≠ d+1 → Subsingleton (RelH k i (EuclideanSpace ℝ (Fin (d+1))) Kᶜ)) ∧
   Nonempty (RelH k (d+1) (EuclideanSpace ℝ (Fin (d+1))) Kᶜ ≃ₗ[k] k):=by
 let E:=EuclideanSpace ℝ (Fin (d+1))
 rcases hKne with ⟨x₀,hx₀⟩
 obtain ⟨R₀,hR₀⟩:=hKc.isBounded.subset_ball x₀
 let R:=max R₀ 1
 have hR:0 < R:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
 have hKR:K ⊆ Metric.ball x₀ R:=le_trans hR₀ (Metric.ball_subset_ball (le_max_left _ _))
 have eCompl:=_ap d K hKc hKconv x₀ hx₀ R hR hKR
 haveI:ContractibleSpace E:=inferInstance
 let S:=(_bI k (Kᶜ : Set E)).ses
 have hIsoSub:∀ i,Nonempty ((_bI k (Kᶜ : Set E)).toCpx.H i ≃ₗ[k] SingH k i (_cH d)):=fun i =>
   ⟨(LinearEquiv.ofBijective _ (_p k (Kᶜ : Set E) i)).symm.trans
     (SingH.ofHomotopyEquiv k i eCompl)⟩
 have hE_van:∀ i,0 < i → Subsingleton (SingH k i E):=fun i hi =>
   _b k i E hi
 have hne_compl:Nonempty (Kᶜ : Set E) :=
   ⟨eCompl.invFun ⟨EuclideanSpace.single (0:Fin (d+1)) 1,by simp⟩⟩
 have hE0_surj:Function.Surjective (S.i.mapH 0):=by
   intro c
   let haugE:=_b6 k E
   rcases haugE.surjective (haugE c) with ⟨_,_⟩
   have hne_c:(Kᶜ : Set E).Nonempty:=⟨hne_compl.some.1,hne_compl.some.2⟩
   rcases hne_c with ⟨y,hy⟩
   let σ0:Sing 0 E:=ContinuousMap.const _ y
   have hσ0:Finsupp.single σ0 (haugE c) ∈ _ch k (Kᶜ : Set E) 0:=fun τ hτ => by
     have : τ = σ0:=by
       by_contra h;exact hτ (Finsupp.single_eq_of_ne h)
     subst this;rintro _ ⟨_,rfl⟩;exact hy
   refine ⟨(_bI k (Kᶜ : Set E)).toCpx.mkH 0 ⟨Finsupp.single σ0 (haugE c),hσ0⟩ trivial,?_⟩
   apply haugE.injective
   have h1:S.i.mapH 0 ((_bI k (Kᶜ : Set E)).toCpx.mkH 0 ⟨Finsupp.single σ0 (haugE c),hσ0⟩ trivial) =
       (SingCpx k E).mkH 0 (Finsupp.single σ0 (haugE c)) trivial:=rfl
   rw [h1]
   change _cZ k E ((SingCpx k E).mkH 0 (Finsupp.single σ0 (haugE c)) trivial)=haugE c
   exact (_ci k E (Finsupp.single σ0 (haugE c)) trivial).trans (by
     change (Finsupp.linearCombination k (fun _:Sing 0 E=>(1:k))) (Finsupp.single σ0 (haugE c))=haugE c
     rw [Finsupp.linearCombination_single,smul_eq_mul,mul_one])
 constructor
 · intro i hi
   cases i with
   | zero =>
     refine subsingleton_iff.mpr fun a b => ?_
     have h1:∀ z:RelH k 0 E Kᶜ,z=0:=fun z=>by
       rcases S.p_mapH_zero_surj z with ⟨c,rfl⟩
       rcases hE0_surj c with ⟨a',rfl⟩
       have:S.i.mapH 0 a' ∈ LinearMap.ker (S.p.mapH 0):=by rw [← S.exact_B 0];exact ⟨a',rfl⟩
       exact this
     rw [h1 a,h1 b]
   | succ m =>
     haveI hEm:Subsingleton (SingH k (m+1) E):=hE_van (m+1) (by omega)
     cases m with
     | zero =>
       have hd1:1 ≤ d:=by omega
       have hS0:Nonempty (SingH k 0 (_cH d) ≃ₗ[k] k):=by
         haveI:PathConnectedSpace (_cH d):=by
           cases d with | zero=>omega | succ e=>exact _g e
         exact ⟨_b6 k (_cH d)⟩
       haveI:Module.Finite k ((_bI k (Kᶜ : Set E)).toCpx.H 0) :=
         Module.Finite.equiv ((hIsoSub 0).some.trans hS0.some).symm
       have hfin_dom:Module.finrank k ((_bI k (Kᶜ : Set E)).toCpx.H 0)=1:=by
         rw [LinearEquiv.finrank_eq ((hIsoSub 0).some.trans hS0.some),Module.finrank_self]
       have hfin_cod:Module.finrank k (SingH k 0 E)=1:=by
         rw [LinearEquiv.finrank_eq (_b6 k E),Module.finrank_self]
       have hfin_ker:Module.finrank k (LinearMap.ker (S.i.mapH 0))=0:=by
         have hrn:=LinearMap.finrank_range_add_finrank_ker (S.i.mapH 0)
         rw [LinearMap.range_eq_top.mpr hE0_surj,finrank_top,hfin_cod,hfin_dom] at hrn
         omega
       have hδ_inj:Function.Injective (S.delta 0):=by
         rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff];intro c hc
         have hc':c ∈ LinearMap.range (S.p.mapH 1):=by rw [S.exact_C 0];exact hc
         rcases hc' with ⟨b,hb⟩
         rw [Subsingleton.elim b 0,map_zero] at hb;exact hb.symm
       have hrange_eq:LinearMap.range (S.delta 0)=LinearMap.ker (S.i.mapH 0):=by
         exact S.exact_A 0
       have hfin_rel:Module.finrank k (RelH k 1 E Kᶜ)=0 :=
         (LinearEquiv.ofInjective (S.delta 0) hδ_inj).finrank_eq.trans
           ((congrArg (fun M:Submodule k _=>Module.finrank k M) hrange_eq).trans hfin_ker)
       haveI:Module.Finite k (RelH k 1 E Kᶜ):=by
         refine Module.Finite.of_injective (S.delta 0) hδ_inj
       exact Module.finrank_zero_iff.mp hfin_rel
     | succ r =>
       haveI hS_van:Subsingleton (SingH k (r+1) (_cH d)) :=
         (_ae k d).1 (r+1) (by omega) (by omega)
       haveI hSub_van:Subsingleton ((_bI k (Kᶜ : Set E)).toCpx.H (r+1)) :=
         (hIsoSub (r+1)).some.toEquiv.subsingleton_congr.mpr hS_van
       exact Cpx.subsingleton_of_exact (S.p.mapH (r+2)) (S.delta (r+1)) (S.exact_C (r+1))
 ·
   cases d with
   | zero =>
     haveI hE1:Subsingleton (SingH k 1 E):=hE_van 1 (by omega)
     have hδ_inj:Function.Injective (S.delta 0):=by
       rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff];intro c hc
       have hc':c ∈ LinearMap.range (S.p.mapH 1):=by rw [S.exact_C 0];exact hc
       rcases hc' with ⟨b,hb⟩
       rw [Subsingleton.elim b 0,map_zero] at hb;exact hb.symm
     haveI:Module.Finite k ((_bI k (Kᶜ : Set E)).toCpx.H 0) :=
       Module.Finite.equiv ((hIsoSub 0).some.trans (_5 k).1.some).symm
     haveI:Module.Finite k (RelH k 1 E Kᶜ):=Module.Finite.of_injective (S.delta 0) hδ_inj
     have hfin_dom:Module.finrank k ((_bI k (Kᶜ : Set E)).toCpx.H 0)=2:=by
       rw [LinearEquiv.finrank_eq ((hIsoSub 0).some.trans (_5 k).1.some)];simp
     have hfin_cod:Module.finrank k (SingH k 0 E)=1:=by
       rw [LinearEquiv.finrank_eq (_b6 k E),Module.finrank_self]
     have hfin_ker:Module.finrank k (LinearMap.ker (S.i.mapH 0))=1:=by
       have hrn:=LinearMap.finrank_range_add_finrank_ker (S.i.mapH 0)
       rw [LinearMap.range_eq_top.mpr hE0_surj,finrank_top,hfin_cod,hfin_dom] at hrn
       omega
     have hrange_eq:LinearMap.range (S.delta 0)=LinearMap.ker (S.i.mapH 0):=by
       exact S.exact_A 0
     have hfin_rel:Module.finrank k (RelH k 1 E Kᶜ)=1 :=
       (LinearEquiv.ofInjective (S.delta 0) hδ_inj).finrank_eq.trans
         ((congrArg (fun M:Submodule k _=>Module.finrank k M) hrange_eq).trans hfin_ker)
     exact ⟨LinearEquiv.ofFinrankEq _ k (by
       dsimp only [E] at hfin_rel;rw [hfin_rel,Module.finrank_self])⟩
   | succ e =>
     haveI hE1:Subsingleton (SingH k (e+2) E):=hE_van (e+2) (by omega)
     haveI hE0:Subsingleton (SingH k (e+1) E):=hE_van (e+1) (by omega)
     have hbij:Function.Bijective (S.delta (e+1)):=by
       constructor
       · rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff];intro c hc
         have hc':c ∈ LinearMap.range (S.p.mapH (e+2)):=by rw [S.exact_C (e+1)];exact hc
         rcases hc' with ⟨b,hb⟩
         rw [Subsingleton.elim b 0,map_zero] at hb;exact hb.symm
       · intro a;have:a ∈ LinearMap.range (S.delta (e+1)):=by rw [S.exact_A (e+1)];exact Subsingleton.elim _ _
         exact this
     exact ⟨(LinearEquiv.ofBijective (S.delta (e+1)) hbij).trans
       ((hIsoSub (e+1)).some.trans ((_ae k (e+1)).2 (by omega)).some)⟩
theorem _t (k:Type) [Field k] (d : ℕ)
   {K₁ K₂ : Set (EuclideanSpace ℝ (Fin (d + 1)))}
   (hK₁c:IsCompact K₁) (hK₁conv:Convex ℝ K₁) (hK₁ne:K₁.Nonempty)
   (hK₂c:IsCompact K₂) (hK₂conv:Convex ℝ K₂) (hsub:K₁ ⊆ K₂) :
   Function.Bijective (_cp k (_sCM hsub) (d+1)):=by
 let E:=EuclideanSpace ℝ (Fin (d+1))
 rcases hK₁ne with ⟨x₀,hx₀⟩
 obtain ⟨R₀,hR₀⟩:=hK₂c.isBounded.subset_ball x₀
 let R:=max R₀ 1
 have hR:0 < R:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
 have hK₂R:K₂ ⊆ Metric.ball x₀ R:=le_trans hR₀ (Metric.ball_subset_ball (le_max_left _ _))
 have hK₁R:K₁ ⊆ Metric.ball x₀ R:=le_trans hsub hK₂R
 let e₂ := _ap d K₂ hK₂c hK₂conv x₀ (hsub hx₀) R hR hK₂R
 let e₁ := _ap d K₁ hK₁c hK₁conv x₀ hx₀ R hR hK₁R
 let inc:C((K₂ᶜ : Set E),(K₁ᶜ : Set E)) :=
   ⟨fun x=>⟨x.1,fun h=>x.2 (hsub h)⟩,continuous_subtype_val.subtype_mk _⟩
 have hcomm_j:inc.comp e₂.invFun=e₁.invFun:=by
   apply ContinuousMap.ext;intro u;apply Subtype.ext
   exact (_l d K₂ hK₂c hK₂conv x₀ (hsub hx₀) R hR hK₂R u).trans
     (_l d K₁ hK₁c hK₁conv x₀ hx₀ R hR hK₁R u).symm
 have hinc_bij:Function.Bijective (SingH.map k d inc):=by
   have hcomp_eq:SingH.map k d inc ∘ SingH.map k d e₂.invFun=SingH.map k d e₁.invFun:=by
     rw [← LinearMap.coe_comp,← SingH.map_comp,hcomm_j]
   have h1:=(SingH.ofHomotopyEquiv k d e₁).symm.bijective
   have h2:=(SingH.ofHomotopyEquiv k d e₂).symm.bijective
   refine ⟨fun a b hab => ?_,fun c => ?_⟩
   · rcases h2.2 a with ⟨a',rfl⟩
     rcases h2.2 b with ⟨b',rfl⟩
     have h1e:SingH.map k d e₁.invFun a'=SingH.map k d e₁.invFun b':=by
       have:=congrFun hcomp_eq;exact (this a').symm.trans (hab.trans (this b'))
     exact congrArg (SingH.map k d e₂.invFun) (h1.1 h1e)
   · rcases h1.2 c with ⟨x,hx⟩
     exact ⟨SingH.map k d e₂.invFun x,(congrFun hcomp_eq x).trans hx⟩
 let S₂ := (_bI k (K₂ᶜ : Set E)).ses
 let S₁ := (_bI k (K₁ᶜ : Set E)).ses
 let fA:Cpx.Hom (_bI k (K₂ᶜ : Set E)).toCpx (_bI k (K₁ᶜ : Set E)).toCpx :=
   { f := fun p =>
       { toFun := fun ⟨c, hc⟩ => ⟨c, fun σ hσ => (hc σ hσ).trans (_sCM hsub)⟩
         map_add':=fun _ _=>rfl
         map_smul':=fun _ _=>rfl }
     comm:=fun _ _=>rfl }
 let fC:Cpx.Hom (RelCpx k E K₂ᶜ) (RelCpx k E K₁ᶜ) :=
   { f := fun p => Submodule.mapQ _ _ LinearMap.id (fun _ hc σ hσ => (hc σ hσ).trans (_sCM hsub))
     comm:=fun _ x=>by refine Quotient.inductionOn' x fun _=>rfl }
 have hnat:=Cpx.SES.delta_nat S₂ S₁ fA (Cpx.Hom.id _) fC (fun _ _=>rfl)
   (fun _ x=>rfl) d
 have hfA_bij:Function.Bijective (fA.mapH d):=by
   have h1:Cpx.Hom.comp (_bG k (K₁ᶜ : Set E)) (SingCpx.map k inc) =
       Cpx.Hom.comp fA (_bG k (K₂ᶜ : Set E)):=by
     apply Cpx.Hom.ext;funext p;apply Finsupp.lhom_ext';intro x;apply LinearMap.ext_ring;apply Subtype.ext
     apply Finsupp.ext;intro τ
     have:(Finsupp.lmapDomain k k (Sing.map (_bR K₁ᶜ) (p:=p))).comp
         (Finsupp.lmapDomain k k (Sing.map inc (p:=p))) =
       Finsupp.lmapDomain k k (Sing.map (_bR K₂ᶜ) (p:=p)):=by
       apply Finsupp.lhom_ext';intro σ;apply LinearMap.ext_ring
       simp only [LinearMap.comp_apply,Finsupp.lsingle_apply,Finsupp.lmapDomain_apply,
         Finsupp.mapDomain_single]
       rfl
     exact congrArg (fun f:Sing p E →₀ k=>f τ) (_lCF this (Finsupp.single x 1))
   have heq:=congrArg (fun φ => Cpx.Hom.mapH φ d) h1
   rw [Cpx.Hom.mapH_comp,Cpx.Hom.mapH_comp] at heq
   have hiso₁ : Function.Bijective ((_bG k (K₁ᶜ : Set E)).mapH d) :=
     _p k (K₁ᶜ : Set E) d
   have hiso₂ : Function.Bijective ((_bG k (K₂ᶜ : Set E)).mapH d) :=
     _p k (K₂ᶜ : Set E) d
   have hcomp_bij:Function.Bijective (fA.mapH d ∘ (_bG k (K₂ᶜ : Set E)).mapH d):=by
     change Function.Bijective ((fA.mapH d).comp ((_bG k (K₂ᶜ : Set E)).mapH d))
     rw [← heq];exact hiso₁.comp hinc_bij
   exact ⟨fun a b hab=>by
       rcases hiso₂.2 a with ⟨a',rfl⟩;rcases hiso₂.2 b with ⟨b',rfl⟩
       exact congrArg _ (hcomp_bij.1 hab),
     fun c=>let ⟨x,hx⟩:=hcomp_bij.2 c;⟨_,hx⟩⟩
 haveI:Subsingleton (SingH k (d+1) E):=_b k (d+1) E (by omega)
 have hδ₂_inj:Function.Injective (S₂.delta d):=by
   rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff];intro c hc
   have hc':c ∈ LinearMap.range (S₂.p.mapH (d+1)):=by rw [S₂.exact_C d];exact hc
   rcases hc' with ⟨b,hb⟩
   rw [Subsingleton.elim b 0,map_zero] at hb;exact hb.symm
 have hδ₁_inj:Function.Injective (S₁.delta d):=by
   rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff];intro c hc
   have hc':c ∈ LinearMap.range (S₁.p.mapH (d+1)):=by rw [S₁.exact_C d];exact hc
   rcases hc' with ⟨b,hb⟩
   rw [Subsingleton.elim b 0,map_zero] at hb;exact hb.symm
 have hcomm_fn:∀ x,S₁.delta d (fC.mapH (d+1) x)=fA.mapH d (S₂.delta d x) :=
   fun x=>(_lCF hnat x).symm
 change Function.Bijective (fC.mapH (d+1))
 constructor
 · intro a b hab
   exact hδ₂_inj (hfA_bij.1 (by rw [← hcomm_fn a,← hcomm_fn b,hab]))
 · intro y
   have h1 : S₁.i.mapH d (S₁.delta d y) = 0 := by change S₁.delta d y ∈ LinearMap.ker (S₁.i.mapH d); rw [← S₁.exact_A d]; exact ⟨y, rfl⟩
   rcases hfA_bij.2 (S₁.delta d y) with ⟨z,hz⟩
   have hz_ker:S₂.i.mapH d z=0:=by
     cases d with
     | succ e =>
       haveI:=_b k (e+1) E (by omega)
       exact Subsingleton.elim _ _
     | zero =>
       let haugE:=_b6 k E
       apply haugE.injective
       rw [map_zero]
       have heq_aug:haugE (S₂.i.mapH 0 z)=haugE (S₁.i.mapH 0 (fA.mapH 0 z)):=by
         have:S₁.i.mapH 0 (fA.mapH 0 z)=S₂.i.mapH 0 z:=by
           induction z using Cpx.H_ind with | h x hx=>rfl
         rw [this]
       rw [heq_aug,hz,h1,map_zero]
   have hz':z ∈ LinearMap.range (S₂.delta d):=by rw [S₂.exact_A d];exact hz_ker
   rcases hz' with ⟨x,hx⟩
   exact ⟨x,hδ₁_inj ((hcomm_fn x).trans ((congrArg (fA.mapH d) hx).trans hz))⟩
theorem _s (k:Type) [Field k] (d : ℕ) :
   ∀ (L:List (Set (EuclideanSpace ℝ (Fin (d+1))))),
     (∀ K ∈ L,IsCompact K ∧ Convex ℝ K) →
     let S := ⋃ K ∈ L,K
     (∀ i : ℕ,d+1 < i → Subsingleton (RelH k i (EuclideanSpace ℝ (Fin (d+1))) Sᶜ)) ∧
     (∀ α : RelH k (d+1) (EuclideanSpace ℝ (Fin (d+1))) Sᶜ,
       (∀ x (hx:x ∈ S),
         _cp k (_sCM (_sSM hx)) (d+1) α = 0) →
       α = 0)
 | [],_=>by
   have hS:(⋃ K ∈ ([]:List (Set (EuclideanSpace ℝ (Fin (d+1))))),K)ᶜ = Set.univ:=by simp
   have hsub:∀ i,Subsingleton (RelH k i (EuclideanSpace ℝ (Fin (d+1))) Set.univ):=fun i=>by
     refine subsingleton_iff.mpr fun a b => ?_
     induction a using Cpx.H_ind with | h x hx =>
     induction b using Cpx.H_ind with | h y hy =>
     have hx0:x=0:=Quotient.inductionOn' x fun c =>
       (Submodule.Quotient.mk_eq_zero _).mpr fun σ _=>Set.subset_univ _
     have hy0:y=0:=Quotient.inductionOn' y fun c =>
       (Submodule.Quotient.mk_eq_zero _).mpr fun σ _=>Set.subset_univ _
     rw [Cpx.mkH_eq_mkH_iff];exact ⟨0,by rw [map_zero,hx0,hy0,sub_self]⟩
   refine ⟨fun i _ => ?_,fun α _ => ?_⟩
   · have:=hsub i;rwa [hS]
   · have:Subsingleton (RelH k (d+1) (EuclideanSpace ℝ (Fin (d+1))) (⋃ K ∈ ([]:List (Set (EuclideanSpace ℝ (Fin (d+1))))),K)ᶜ):=by
       rw [hS];exact hsub (d+1)
     exact this.elim α 0
 | K :: L,hL=>by
   let E:=EuclideanSpace ℝ (Fin (d+1))
   have ⟨hKc,hKconv⟩:=hL K (by simp)
   have hL':∀ C ∈ L,IsCompact C ∧ Convex ℝ C:=fun C hC=>hL C (by simp [hC])
   have ⟨hIH_van,hIH_inj⟩:=_s k d L hL'
   have hLI_prop:∀ C ∈ L.map (K ∩ ·),IsCompact C ∧ Convex ℝ C:=by
     intro C hC;rcases List.mem_map.mp hC with ⟨C',hC',rfl⟩
     exact ⟨hKc.inter_right (hL' C' hC').1.isClosed,hKconv.inter (hL' C' hC').2⟩
   have ⟨hInt_van,_⟩:=_s k d (L.map (K ∩ ·)) hLI_prop
   let SL:Set E := ⋃ C ∈ L,C
   let SI:Set E := ⋃ C ∈ L.map (K ∩ ·),C
   let S:Set E := ⋃ C ∈ (K :: L),C
   have hSL_comp:IsCompact SL:=by
     have:SL = ⋃ C ∈ L.toFinset,C:=by ext x;simp [SL]
     rw [this];exact L.toFinset.isCompact_biUnion fun C hC=>(hL' C (List.mem_toFinset.mp hC)).1
   have hS_eq:S=K ∪ SL:=by ext x;simp [S,SL]
   have hSI_eq:SI=K ∩ SL:=by
     ext x;simp only [SI,SL,Set.mem_iUnion,Set.mem_inter_iff,List.mem_map]
     constructor
     · rintro ⟨_,⟨C,hC,rfl⟩,hxK,hxC⟩;exact ⟨hxK,C,hC,hxC⟩
     · rintro ⟨hxK,C,hC,hxC⟩;exact ⟨K ∩ C,⟨C,hC,rfl⟩,hxK,hxC⟩
   have hA_open:IsOpen Kᶜ := hKc.isClosed.isOpen_compl
   have hB_open:IsOpen SLᶜ := hSL_comp.isClosed.isOpen_compl
   have hAB_inter:Kᶜ ∩ SLᶜ = Sᶜ := by rw [hS_eq,Set.compl_union]
   have hAB_union:Kᶜ ∪ SLᶜ = SIᶜ := by rw [hSI_eq,Set.compl_inter]
   have hK_van:∀ i,d+1 < i → Subsingleton (RelH k i E Kᶜ):=fun i hi=>by
     by_cases hKne:K.Nonempty
     · exact (_aS k d K hKc hKconv hKne).1 i (by omega)
     · rw [Set.not_nonempty_iff_eq_empty.mp hKne,Set.compl_empty]
       refine subsingleton_iff.mpr fun a b => ?_
       induction a using Cpx.H_ind with | h x _ =>
       induction b using Cpx.H_ind with | h y _ =>
       have hx0:x=0:=Quotient.inductionOn' x fun _=>(Submodule.Quotient.mk_eq_zero _).mpr fun _ _=>Set.subset_univ _
       have hy0:y=0:=Quotient.inductionOn' y fun _=>(Submodule.Quotient.mk_eq_zero _).mpr fun _ _=>Set.subset_univ _
       rw [Cpx.mkH_eq_mkH_iff];exact ⟨0,by rw [map_zero,hx0,hy0,sub_self]⟩
   constructor
   · intro i hi
     haveI:=hK_van i hi
     haveI:=hIH_van i hi
     haveI hInt_sub:Subsingleton (RelH k (i+1) E (Kᶜ ∪ SLᶜ)):=by
       rw [hAB_union];exact hInt_van (i+1) (by omega)
     rw [← hAB_inter]
     exact _f Kᶜ SLᶜ hA_open hB_open i
   · intro α hα
     let hK_sub:Sᶜ ⊆ Kᶜ := _sCM (fun x hx=>by
       show x ∈ ⋃ C ∈ (K :: L),C;exact Set.mem_biUnion (List.mem_cons_self ..) hx)
     let hL_sub:Sᶜ ⊆ SLᶜ := _sCM (fun x hx=>by
       show x ∈ ⋃ C ∈ (K :: L),C
       rcases Set.mem_iUnion₂.mp hx with ⟨C,hC,hxC⟩
       exact Set.mem_biUnion (List.mem_cons_of_mem _ hC) hxC)
     let αK:RelH k (d+1) E Kᶜ := _cp k hK_sub (d+1) α
     let αL:RelH k (d+1) E SLᶜ := _cp k hL_sub (d+1) α
     have hαK_zero : αK=0:=by
       by_cases hKne:K.Nonempty
       · rcases hKne with ⟨x,hx⟩
         have hbij:=_t k d isCompact_singleton (convex_singleton x)
           ⟨x,rfl⟩ hKc hKconv (_sSM hx)
         apply hbij.1
         rw [map_zero]
         have hcomp:=_lCF (_bp k hK_sub
           (_sCM (_sSM hx)) (d+1)) α
         exact hcomp.trans (hα x (Set.mem_biUnion (List.mem_cons_self ..) hx))
       · have hsubK:Subsingleton (RelH k (d+1) E Kᶜ):=by
           rw [Set.not_nonempty_iff_eq_empty.mp hKne,Set.compl_empty]
           refine subsingleton_iff.mpr fun a b => ?_
           induction a using Cpx.H_ind with | h x _ =>
           induction b using Cpx.H_ind with | h y _ =>
           have hx0:x=0:=Quotient.inductionOn' x fun _=>(Submodule.Quotient.mk_eq_zero _).mpr fun _ _=>Set.subset_univ _
           have hy0:y=0:=Quotient.inductionOn' y fun _=>(Submodule.Quotient.mk_eq_zero _).mpr fun _ _=>Set.subset_univ _
           rw [Cpx.mkH_eq_mkH_iff];exact ⟨0,by rw [map_zero,hx0,hy0,sub_self]⟩
         exact hsubK.elim αK 0
     have hαL_zero : αL=0:=hIH_inj αL fun x hx=>by
       have hcomp:=_lCF (_bp k hL_sub
         (_sCM (_sSM hx)) (d+1)) α
       rcases Set.mem_iUnion₂.mp hx with ⟨C,hC,hxC⟩
       exact hcomp.trans (hα x (Set.mem_biUnion (List.mem_cons_of_mem _ hC) hxC))
     let Srel:=_b1 k Kᶜ SLᶜ
     haveI hInt_top:Subsingleton ((_aX k Kᶜ SLᶜ).H (d+2)):=by
       have hq:=_D k Kᶜ SLᶜ hA_open hB_open (d+2)
       haveI:Subsingleton (RelH k (d+2) E (Kᶜ ∪ SLᶜ)):=by
         rw [hAB_union];exact hInt_van (d+2) (by omega)
       exact (LinearEquiv.ofBijective _ hq).toEquiv.subsingleton_congr.mpr inferInstance
     let α':RelH k (d+1) E (Kᶜ ∩ SLᶜ) :=
       _cp k (by rw [hAB_inter]) (d+1) α
     have hα'_ker:Srel.i.mapH (d+1) α'=0:=by
       induction α using Cpx.H_ind with | h x hx =>
       let mK:Cpx.Hom (RelCpx k E Sᶜ) (RelCpx k E Kᶜ) :=
         { f := fun _ => Submodule.mapQ _ _ LinearMap.id (fun _ hc σ hσ => (hc σ hσ).trans hK_sub)
           comm:=fun _ y=>Quotient.inductionOn' y fun _=>rfl }
       let mL:Cpx.Hom (RelCpx k E Sᶜ) (RelCpx k E SLᶜ) :=
         { f := fun _ => Submodule.mapQ _ _ LinearMap.id (fun _ hc σ hσ => (hc σ hσ).trans hL_sub)
           comm:=fun _ y=>Quotient.inductionOn' y fun _=>rfl }
       have h1:(RelCpx k E Kᶜ).mkH (d+1) (mK.f (d+1) x) (mK.map_Z (d+1) hx)=0:=hαK_zero
       have h2:(RelCpx k E SLᶜ).mkH (d+1) (mL.f (d+1) x) (mL.map_Z (d+1) hx)=0:=hαL_zero
       rw [Cpx.mkH_eq_zero_iff] at h1 h2
       rcases h1 with ⟨w1,hw1⟩;rcases h2 with ⟨w2,hw2⟩
       change Srel.i.mapH (d+1) (_cp k (by rw [hAB_inter]) (d+1) ((RelCpx k E Sᶜ).mkH (d+1) x hx))=0
       rw [_cp,Cpx.Hom.mapH_mkH,Cpx.Hom.mapH_mkH,Cpx.mkH_eq_zero_iff]
       refine ⟨(w1,w2),Prod.ext ?_ ?_⟩
       · exact hw1.trans (Quotient.inductionOn' x fun _=>rfl)
       · exact hw2.trans (Quotient.inductionOn' x fun _=>rfl)
     have hα'r : α' ∈ LinearMap.range (Srel.delta (d+1)):=by rw [Srel.exact_A (d+1)];exact hα'_ker
     rcases hα'r with ⟨c,hc⟩
     rw [Subsingleton.elim c 0,map_zero] at hc
     have hα'_eq : α'=0:=hc.symm
     have hback:=LinearMap.congr_fun (_bp k (by rw [hAB_inter]:Sᶜ ⊆ Kᶜ ∩ SLᶜ)
       (by rw [hAB_inter]:Kᶜ ∩ SLᶜ ⊆ Sᶜ) (d+1)) α
     have hid:_cp k (le_rfl:Sᶜ ⊆ Sᶜ) (d+1)=LinearMap.id:=by
       apply LinearMap.ext;intro z;induction z using Cpx.H_ind with | h y hy =>
       change (RelCpx k E Sᶜ).mkH (d+1)
         (Submodule.mapQ (_ch k Sᶜ (d+1)) (_ch k Sᶜ (d+1)) LinearMap.id le_rfl y) _ =
         (RelCpx k E Sᶜ).mkH (d+1) y hy
       congr 1;refine Quotient.inductionOn' y fun c => ?_
       exact (Submodule.mapQ_apply (_ch k Sᶜ (d+1)) (_ch k Sᶜ (d+1)) LinearMap.id _).trans rfl
     rw [hid,LinearMap.id_apply] at hback
     rw [← hback,LinearMap.comp_apply,show _cp k (by rw [hAB_inter]:Sᶜ ⊆ Kᶜ ∩ SLᶜ) (d+1) α = α' from rfl,
         hα'_eq,map_zero]
termination_by L _=>L.length
end LocalHomologyThm
abbrev _cE (n : ℕ):=EuclideanSpace ℝ (Fin n)
def IsAffineManifold (n : ℕ) (M:Type) [TopologicalSpace M] [ChartedSpace (_cE n) M]:Prop :=
 ∀ p q:M,
   let e:=(chartAt (_cE n) p).symm.trans (chartAt (_cE n) q)
   ∀ x ∈ e.source,
     ∃ U:Set (_cE n),IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧
       ∃ a:_cE n ≃ᵃ[ℝ] _cE n,Set.EqOn e a U
structure GoodCover (n : ℕ) (M:Type) [TopologicalSpace M] [ChartedSpace (_cE n) M] where
 m : ℕ
 base:Fin m → M
 center:Fin m → _cE n
 radius:Fin m → ℝ
 innerRadius:Fin m → ℝ
 radius_pos:∀ i,0 < radius i
 innerRadius_pos:∀ i,0 < innerRadius i
 innerRadius_lt:∀ i,innerRadius i < radius i
 ball_subset_target:∀ i,Metric.ball (center i) (radius i) ⊆ (chartAt (_cE n) (base i)).target
 cover_closed:∀ x:M,∃ i,x ∈ (chartAt (_cE n) (base i)).symm ''
   Metric.closedBall (center i) (innerRadius i)
 aff_transition:∀ i j:Fin m,∃ a:_cE n ≃ᵃ[ℝ] _cE n,
   ∀ x ∈ ((chartAt (_cE n) (base i)).symm '' Metric.ball (center i) (radius i)) ∩
         ((chartAt (_cE n) (base j)).symm '' Metric.ball (center j) (radius j)),
     chartAt (_cE n) (base j) x=a (chartAt (_cE n) (base i) x)
namespace GoodCover
variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (_cE n) M]
variable (G:GoodCover n M)
def U (i:Fin G.m):Set M :=
 (chartAt (_cE n) (G.base i)).symm '' Metric.ball (G.center i) (G.radius i)
def K (i:Fin G.m):Set M :=
 (chartAt (_cE n) (G.base i)).symm '' Metric.closedBall (G.center i) (G.innerRadius i)
lemma U_eq_preimage (i:Fin G.m) :
   G.U i=(chartAt (_cE n) (G.base i)).source ∩
     (chartAt (_cE n) (G.base i)) ⁻¹' Metric.ball (G.center i) (G.radius i):=by
 ext x;constructor
 · rintro ⟨y,hy,rfl⟩
   have hyt:y ∈ (chartAt (_cE n) (G.base i)).target:=G.ball_subset_target i hy
   refine ⟨(chartAt (_cE n) (G.base i)).map_target hyt,?_⟩
   simpa [(chartAt (_cE n) (G.base i)).right_inv hyt] using hy
 · rintro ⟨hxs,hxy⟩
   exact ⟨chartAt (_cE n) (G.base i) x,hxy,(chartAt (_cE n) (G.base i)).left_inv hxs⟩
lemma isOpen_U (i:Fin G.m):IsOpen (G.U i):=by
 rw [G.U_eq_preimage]
 exact (chartAt (_cE n) (G.base i)).continuousOn.isOpen_inter_preimage
   (chartAt (_cE n) (G.base i)).open_source Metric.isOpen_ball
lemma K_subset_U (i:Fin G.m):G.K i ⊆ G.U i:=by
 rintro _ ⟨y,hy,rfl⟩
 exact ⟨y,Metric.closedBall_subset_ball (G.innerRadius_lt i) hy,rfl⟩
lemma isCompact_K (i:Fin G.m):IsCompact (G.K i):=by
 have hcb:Metric.closedBall (G.center i) (G.innerRadius i) ⊆ (chartAt (_cE n) (G.base i)).target :=
   le_trans (Metric.closedBall_subset_ball (G.innerRadius_lt i)) (G.ball_subset_target i)
 exact (isCompact_closedBall (G.center i) (G.innerRadius i)).image_of_continuousOn
   ((chartAt (_cE n) (G.base i)).symm.continuousOn.mono hcb)
lemma cover_U:∀ x:M,∃ i,x ∈ G.U i:=fun x =>
 let ⟨i,hi⟩:=G.cover_closed x;⟨i,G.K_subset_U i hi⟩
lemma U_subset_source (i:Fin G.m):G.U i ⊆ (chartAt (_cE n) (G.base i)).source:=by
 rw [G.U_eq_preimage];exact Set.inter_subset_left
lemma chart_image_inter_U_convex_open [T2Space M] (I:Finset (Fin G.m)) (i₀ : Fin G.m) (hi₀ : i₀ ∈ I) :
   let W:=chartAt (_cE n) (G.base i₀) '' (⋂ i ∈ I,G.U i)
   IsOpen W ∧ Convex ℝ W ∧ W ⊆ Metric.ball (G.center i₀) (G.radius i₀):=by
 have hinter_open:IsOpen (⋂ i ∈ I,G.U i) :=
   isOpen_biInter_finset fun i _=>G.isOpen_U i
 have hinter_sub:(⋂ i ∈ I,G.U i) ⊆ (chartAt (_cE n) (G.base i₀)).source :=
   le_trans (Set.biInter_subset_of_mem hi₀) (G.U_subset_source i₀)
 refine ⟨(chartAt (_cE n) (G.base i₀)).isOpen_image_of_subset_source hinter_open hinter_sub,?_,?_⟩
 ·
   have hpair_aux:∀ (i:Fin G.m) (a:_cE n ≃ᵃ[ℝ] _cE n),
       (∀ x ∈ G.U i₀ ∩ G.U i,chartAt (_cE n) (G.base i) x=a (chartAt (_cE n) (G.base i₀) x)) →
       (G.U i₀ ∩ G.U i).Nonempty →
       ∀ y ∈ Metric.ball (G.center i₀) (G.radius i₀),
         a y ∈ Metric.ball (G.center i) (G.radius i) →
         (chartAt (_cE n) (G.base i₀)).symm y ∈ G.U i:=by
     intro i a ha_eq hne_pair
     set C:Set (_cE n) :=
       Metric.ball (G.center i₀) (G.radius i₀) ∩ a ⁻¹' Metric.ball (G.center i) (G.radius i)
     set S:Set (_cE n):=C ∩ (chartAt (_cE n) (G.base i₀)).symm ⁻¹' G.U i
     have hC_conv:Convex ℝ C :=
       (convex_ball _ _).inter ((convex_ball _ _).affine_preimage a.toAffineMap)
     have ha_cont:Continuous a:=a.toAffineMap.continuous_of_finiteDimensional
     have hS_ne:S.Nonempty:=by
       rcases hne_pair with ⟨x,hxi₀,hxi⟩
       have hxs₀ : x ∈ (chartAt (_cE n) (G.base i₀)).source:=G.U_subset_source i₀ hxi₀
       refine ⟨chartAt (_cE n) (G.base i₀) x,⟨?_,?_⟩,?_⟩
       · rw [G.U_eq_preimage] at hxi₀;exact hxi₀.2
       · change a (chartAt (_cE n) (G.base i₀) x) ∈ Metric.ball (G.center i) (G.radius i)
         rw [← ha_eq x ⟨hxi₀,hxi⟩];rw [G.U_eq_preimage] at hxi;exact hxi.2
       · change (chartAt (_cE n) (G.base i₀)).symm (chartAt (_cE n) (G.base i₀) x) ∈ G.U i
         rwa [(chartAt (_cE n) (G.base i₀)).left_inv hxs₀]
     have hS_open:IsOpen S :=
       ((chartAt (_cE n) (G.base i₀)).symm.continuousOn.mono
         (le_trans _iSL (G.ball_subset_target i₀))).isOpen_inter_preimage
         (Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage ha_cont)) (G.isOpen_U i)
     have hS_closed_in_C:IsClosed ((Subtype.val:C → _cE n) ⁻¹' S):=by
       rw [← isSeqClosed_iff_isClosed]
       intro ys y hys hy
       have hconv_x:Filter.Tendsto (fun k=>(chartAt (_cE n) (G.base i₀)).symm (ys k).1)
           Filter.atTop (nhds ((chartAt (_cE n) (G.base i₀)).symm y.1)) :=
         ((chartAt (_cE n) (G.base i₀)).symm.continuousAt
           (G.ball_subset_target i₀ y.2.1)).tendsto.comp (continuous_subtype_val.tendsto y |>.comp hy)
       have hconv_a:Filter.Tendsto (fun k=>a (ys k).1) Filter.atTop (nhds (a y.1)) :=
         (ha_cont.tendsto y.1).comp (continuous_subtype_val.tendsto y |>.comp hy)
       have hconv_x':Filter.Tendsto (fun k=>(chartAt (_cE n) (G.base i)).symm (a (ys k).1))
           Filter.atTop (nhds ((chartAt (_cE n) (G.base i)).symm (a y.1))) :=
         ((chartAt (_cE n) (G.base i)).symm.continuousAt
           (G.ball_subset_target i y.2.2)).tendsto.comp hconv_a
       have heq_seq:∀ k,(chartAt (_cE n) (G.base i)).symm (a (ys k).1) =
           (chartAt (_cE n) (G.base i₀)).symm (ys k).1:=by
         intro k
         have hk_U₀ : (chartAt (_cE n) (G.base i₀)).symm (ys k).1 ∈ G.U i₀ :=
           ⟨(ys k).1,(ys k).2.1,rfl⟩
         have hk_Ui:(chartAt (_cE n) (G.base i₀)).symm (ys k).1 ∈ G.U i:=(hys k).2
         have hval:=ha_eq _ ⟨hk_U₀,hk_Ui⟩
         rw [(chartAt (_cE n) (G.base i₀)).right_inv (G.ball_subset_target i₀ (ys k).2.1)] at hval
         rw [← hval,(chartAt (_cE n) (G.base i)).left_inv (G.U_subset_source i hk_Ui)]
       simp_rw [heq_seq] at hconv_x'
       have hlim_eq:=tendsto_nhds_unique hconv_x hconv_x'
       refine ⟨y.2,?_⟩
       change (chartAt (_cE n) (G.base i₀)).symm y.1 ∈ G.U i
       rw [hlim_eq];exact ⟨a y.1,y.2.2,rfl⟩
     have:PreconnectedSpace C:=isPreconnected_iff_preconnectedSpace.mp hC_conv.isPreconnected
     have huniv:(Subtype.val:C → _cE n) ⁻¹' S=Set.univ :=
       IsClopen.eq_univ ⟨hS_closed_in_C,hS_open.preimage continuous_subtype_val⟩
         (let ⟨y,hy⟩:=hS_ne;⟨⟨y,hy.1⟩,hy⟩)
     intro y hy0 hyi
     have hmem:(⟨y,⟨hy0,hyi⟩⟩:C) ∈ (Subtype.val:C → _cE n) ⁻¹' S:=by
       rw [huniv];trivial
     exact hmem.2
   by_cases hne:(⋂ i ∈ I,G.U i).Nonempty
   · have heq:chartAt (_cE n) (G.base i₀) '' (⋂ i ∈ I,G.U i) =
         Metric.ball (G.center i₀) (G.radius i₀) ∩
         ⋂ i ∈ I,((G.aff_transition i₀ i).choose) ⁻¹' Metric.ball (G.center i) (G.radius i):=by
       ext y;constructor
       · rintro ⟨x,hx,rfl⟩
         have hxi₀ : x ∈ G.U i₀ := Set.mem_iInter₂.mp hx i₀ hi₀
         refine ⟨?_,Set.mem_iInter₂.mpr fun i hi => ?_⟩
         · rw [G.U_eq_preimage] at hxi₀;exact hxi₀.2
         · have hxi:x ∈ G.U i:=Set.mem_iInter₂.mp hx i hi
           have ha:=(G.aff_transition i₀ i).choose_spec x ⟨hxi₀,hxi⟩
           change (G.aff_transition i₀ i).choose (chartAt (_cE n) (G.base i₀) x) ∈
             Metric.ball (G.center i) (G.radius i)
           rw [← ha];rw [G.U_eq_preimage] at hxi;exact hxi.2
       · rintro ⟨hy0,hyI⟩
         have hyt:y ∈ (chartAt (_cE n) (G.base i₀)).target:=G.ball_subset_target i₀ hy0
         refine ⟨(chartAt (_cE n) (G.base i₀)).symm y,Set.mem_iInter₂.mpr fun i hi => ?_,
           (chartAt (_cE n) (G.base i₀)).right_inv hyt⟩
         have hne_pair:(G.U i₀ ∩ G.U i).Nonempty :=
           let ⟨x,hx⟩:=hne;⟨x,Set.mem_iInter₂.mp hx i₀ hi₀,Set.mem_iInter₂.mp hx i hi⟩
         exact hpair_aux i (G.aff_transition i₀ i).choose (G.aff_transition i₀ i).choose_spec
           hne_pair y hy0 (Set.mem_iInter₂.mp hyI i hi)
     rw [heq]
     exact (convex_ball _ _).inter (convex_iInter fun i=>convex_iInter fun _ =>
       (convex_ball _ _).affine_preimage (G.aff_transition i₀ i).choose.toAffineMap)
   · rw [Set.not_nonempty_iff_eq_empty.mp hne,Set.image_empty]
     exact convex_empty
 · rintro _ ⟨x,hx,rfl⟩
   have:=Set.mem_iInter₂.mp hx i₀ hi₀
   rw [G.U_eq_preimage] at this;exact this.2
end GoodCover
section Bridge
open AlgebraicTopology CategoryTheory Limits Simplicial
noncomputable def _aO (M:Type) [TopologicalSpace M] (p : ℕ) :
   ((TopCat.toSSet.obj (TopCat.of M)).obj (.op ⦋p⦌)) ≃ Sing p M where
 toFun σ := ⟨fun s => σ.down.hom (ULift.up s),σ.down.hom.continuous.comp continuous_uliftUp⟩
 invFun τ := ⟨TopCat.ofHom ⟨fun s => τ s.down,τ.continuous.comp continuous_uliftDown⟩⟩
 left_inv σ := ULift.ext _ _ (TopCat.ext fun ⟨s⟩=>rfl)
 right_inv τ := by ext s;rfl
noncomputable def _br (k:Type) [Field k] (M:Type) [TopologicalSpace M] (p : ℕ) :
   ((∐ fun _:(TopCat.toSSet.obj (TopCat.of M)).obj (.op ⦋p⦌)=>ModuleCat.of k k):ModuleCat k) ≅
   ModuleCat.of k (Sing p M →₀ k) :=
 let I:=(TopCat.toSSet.obj (TopCat.of M)).obj (.op ⦋p⦌)
 let e:=_aO M p
 let c:Cofan (fun _:I=>ModuleCat.of k k) :=
   Cofan.mk (ModuleCat.of k (Sing p M →₀ k))
     (fun σ => ModuleCat.ofHom (Finsupp.lsingle (e σ)))
 have hc:IsColimit c :=
   Cofan.IsColimit.mk c
     (fun s=>ModuleCat.ofHom (Finsupp.linearCombination k fun τ => s.inj (e.symm τ) (1:k)))
     (fun s σ => by
       apply ModuleCat.hom_ext;apply LinearMap.ext;intro r
       change Finsupp.linearCombination k (fun τ => s.inj (e.symm τ) (1:k))
         (Finsupp.single (e σ) r)=s.inj σ r
       have hsm:Finsupp.single (e σ) r=r • Finsupp.single (e σ) (1:k):=by
         rw [Finsupp.smul_single,smul_eq_mul,mul_one]
       rw [hsm,map_smul,Finsupp.linearCombination_single,one_smul,e.symm_apply_apply,
           ← map_smul,smul_eq_mul,mul_one])
     (fun s m hm=>by
       apply ModuleCat.hom_ext;apply Finsupp.lhom_ext';intro τ
       apply LinearMap.ext;intro r
       have h1:=_lCF (congrArg ModuleCat.Hom.hom (hm (e.symm τ))) r
       change m (Finsupp.single (e (e.symm τ)) r)=s.inj (e.symm τ) r at h1
       rw [e.apply_symm_apply] at h1
       change m (Finsupp.single τ r) =
         Finsupp.linearCombination k (fun τ'=>s.inj (e.symm τ') (1:k)) (Finsupp.single τ r)
       have hsm:Finsupp.single τ r=r • Finsupp.single τ (1:k):=by
         rw [Finsupp.smul_single,smul_eq_mul,mul_one]
       rw [h1,hsm,map_smul,Finsupp.linearCombination_single,one_smul,← map_smul,
           smul_eq_mul,mul_one])
 IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) hc
lemma _adι (k:Type) [Field k] (M:Type) [TopologicalSpace M] (q : ℕ)
   (τ : (TopCat.toSSet.obj (TopCat.of M)).obj (.op ⦋q⦌)) :
   Sigma.ι (fun _:(TopCat.toSSet.obj (TopCat.of M)).obj (.op ⦋q⦌)=>ModuleCat.of k k) τ ≫
     (_br k M q).hom =
     ModuleCat.ofHom (Finsupp.lsingle (_aO M q τ)):=by
 dsimp [_br,Sigma.ι]
 exact IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) _ (Discrete.mk τ)
lemma _3 (k:Type) [Field k] (M:Type) [TopologicalSpace M] (p : ℕ) :
   (_br k M (p+1)).hom ≫ ModuleCat.ofHom (_cU k M p) =
   (((singularChainComplexFunctor (ModuleCat k)).obj (ModuleCat.of k k)).obj (TopCat.of M)).d (p+1) p ≫
     (_br k M p).hom:=by
 refine colimit.hom_ext fun ⟨σ⟩ => ?_
 apply ModuleCat.hom_ext;apply LinearMap.ext;intro (r:k)
 have hsm:Finsupp.single (_aO M (p+1) σ) r =
     r • Finsupp.single (_aO M (p+1) σ) (1:k):=by
   rw [Finsupp.smul_single,smul_eq_mul,mul_one]
 have hL:(_cU k M p) (Finsupp.single (_aO M (p+1) σ) r) =
     ∑ i:Fin (p+2),((-1:k) ^ i.val) •
       Finsupp.single ((_aO M (p+1) σ).face i) r:=by
   rw [hsm,map_smul,_bF,Finset.smul_sum]
   refine Finset.sum_congr rfl fun i _ => ?_
   rw [smul_comm,Finsupp.smul_single,smul_eq_mul,mul_one]
 have hL_val:((Sigma.ι (fun _:(TopCat.toSSet.obj (TopCat.of M)).obj (.op ⦋p+1⦌)=>ModuleCat.of k k) σ ≫
     (_br k M (p+1)).hom) ≫ ModuleCat.ofHom (_cU k M p)) r =
     ∑ i:Fin (p+2),((-1:k) ^ i.val) •
       Finsupp.single ((_aO M (p+1) σ).face i) r:=by
   rw [_adι];exact hL
 have hR_val:(Sigma.ι (fun _:(TopCat.toSSet.obj (TopCat.of M)).obj (.op ⦋p+1⦌)=>ModuleCat.of k k) σ ≫
     (((singularChainComplexFunctor (ModuleCat k)).obj (ModuleCat.of k k)).obj (TopCat.of M)).d (p+1) p ≫
     (_br k M p).hom) r =
     ∑ i:Fin (p+2),((-1:k) ^ i.val) •
       Finsupp.single ((_aO M (p+1) σ).face i) r:=by
   let X_ss:=((SimplicialObject.whiskering Type (ModuleCat k)).obj (sigmaConst.obj (ModuleCat.of k k))).obj
     (TopCat.toSSet.obj (TopCat.of M))
   let ισ : ModuleCat.of k k ⟶ X_ss.obj (.op ⦋p+1⦌) :=
     Sigma.ι (fun _:(TopCat.toSSet.obj (TopCat.of M)).obj (.op ⦋p+1⦌)=>ModuleCat.of k k) σ
   let gφ : X_ss.obj (.op ⦋p⦌) ⟶ ModuleCat.of k (Sing p M →₀ k):=(_br k M p).hom
   have hmorph : ισ ≫ (AlternatingFaceMapComplex.objD X_ss p) ≫ gφ =
       ∑ i:Fin (p+2),((-1 : ℤ) ^ i.val) •
         ModuleCat.ofHom (Finsupp.lsingle ((_aO M (p+1) σ).face i)):=by
     have h1 : ισ ≫ (∑ i:Fin (p+2),((-1 : ℤ) ^ i.val) • X_ss.δ i) ≫ gφ =
         ∑ i:Fin (p+2),((-1 : ℤ) ^ i.val) • (ισ ≫ X_ss.δ i ≫ gφ):=by
       rw [Preadditive.sum_comp,Preadditive.comp_sum]
       refine Finset.sum_congr rfl fun i _ => ?_
       rw [Preadditive.zsmul_comp,Preadditive.comp_zsmul]
     change ισ ≫ (∑ i:Fin (p+2),((-1 : ℤ) ^ i.val) • X_ss.δ i) ≫ gφ = _
     rw [h1]
     refine Finset.sum_congr rfl fun i _ => ?_
     congr 1
     rw [← Category.assoc]
     have hσ_δ : ισ ≫ X_ss.δ i =
         Sigma.ι (fun _:(TopCat.toSSet.obj (TopCat.of M)).obj (.op ⦋p⦌)=>ModuleCat.of k k)
           ((TopCat.toSSet.obj (TopCat.of M)).δ i σ) :=
       colimit.ι_desc _ _
     rw [hσ_δ]
     exact (_adι k M p ((TopCat.toSSet.obj (TopCat.of M)).δ i σ)).trans
       (by congr 2)
   have hval:=congrArg (fun m:ModuleCat.of k k ⟶ ModuleCat.of k (Sing p M →₀ k)=>m.hom r) hmorph
   change (ισ ≫ (AlternatingFaceMapComplex.objD X_ss p) ≫ gφ).hom r=_ at hval
   have hstep:(((singularChainComplexFunctor (ModuleCat k)).obj (ModuleCat.of k k)).obj (TopCat.of M)).d (p+1) p =
       AlternatingFaceMapComplex.objD X_ss p :=
     ChainComplex.of_d (fun n=>X_ss.obj (.op ⦋n⦌)) (fun n=>AlternatingFaceMapComplex.objD X_ss n) p
   rw [show (Sigma.ι (fun _:(TopCat.toSSet.obj (TopCat.of M)).obj (.op ⦋p+1⦌)=>ModuleCat.of k k) σ ≫
       (((singularChainComplexFunctor (ModuleCat k)).obj (ModuleCat.of k k)).obj (TopCat.of M)).d (p+1) p ≫
       (_br k M p).hom) r =
       (ισ ≫ (AlternatingFaceMapComplex.objD X_ss p) ≫ gφ).hom r from
     congrArg (fun m=>m.hom r) (congrArg (fun d => ισ ≫ d ≫ gφ) hstep)]
   rw [hval,ModuleCat.hom_sum,LinearMap.sum_apply]
   refine Finset.sum_congr rfl fun i _ => ?_
   rw [ModuleCat.hom_zsmul,LinearMap.smul_apply]
   ext τ;simp [zsmul_eq_mul,smul_eq_mul]
 exact hL_val.trans hR_val.symm
noncomputable def _ax (k:Type) [Field k] (i : ℕ) (M:Type) [TopologicalSpace M] :
   ((((singularHomologyFunctor (ModuleCat k) i).obj (ModuleCat.of k k)).obj (TopCat.of M)):Type) ≃ₗ[k]
   SingH k i M:=by
 let K:=((singularChainComplexFunctor (ModuleCat k)).obj (ModuleCat.of k k)).obj (TopCat.of M)
 let L:ChainComplex (ModuleCat k) ℕ := ChainComplex.of
   (fun p=>ModuleCat.of k (Sing p M →₀ k))
   (fun p=>ModuleCat.ofHom (_cU k M p))
   (fun p=>ModuleCat.hom_ext (_aN k M p))
 have eKL:K ≅ L:=HomologicalComplex.Hom.isoOfComponents
   (fun p=>_br k M p)
   (fun p q hpq=>by
     have hqp:q+1=p:=hpq
     subst hqp
     dsimp only [L]
     rw [ChainComplex.of_d]
     exact _3 k M q)
 have eH:K.homology i ≅ L.homology i :=
   (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.down ℕ) i).mapIso eKL
 let e1:(K.homology i:Type) ≃ₗ[k] (L.homology i:Type):=eH.toLinearEquiv
 let eRest:∀ j,(L.homology j:Type) ≃ₗ[k] SingH k j M:=fun j =>
   match j with
   | 0 =>
     let S:=L.sc' 1 0 0
     let eIso:L.homology 0 ≅ S.homology :=
       L.isoSc' 1 0 0 (by simp) (by simp)
         |> fun e=>ShortComplex.homologyMapIso e
     let eS:(S.homology:Type) ≃ₗ[k]
         (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
       S.moduleCatHomologyIso.toLinearEquiv
     have hker:LinearMap.ker S.g.hom=(SingCpx k M).Z 0:=by
       have hg0:S.g=0:=L.shape 0 0 (by simp)
       rw [hg0];simp [SingCpx,Cpx.Z];rfl
     let eQ:(LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) ≃ₗ[k] SingH k 0 M :=
       Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hker) (by
         ext ⟨x,hx⟩
         simp only [Submodule.mem_map,LinearMap.mem_range,Submodule.mem_comap,
           Submodule.coe_subtype]
         constructor
         · rintro ⟨⟨a,ha⟩,⟨y,hy⟩,heq⟩
           exact ⟨y,by
             have h1:=congrArg Subtype.val hy
             have h2:a=x:=congrArg Subtype.val heq
             rw [h2] at h1
             exact h1⟩
         · rintro ⟨y,hy⟩
           have hmem:x ∈ LinearMap.ker S.g.hom:=by rw [hker];exact hx
           exact ⟨⟨x,hmem⟩,⟨y,Subtype.ext hy⟩,rfl⟩)
     eIso.toLinearEquiv.trans (eS.trans eQ)
   | m+1 =>
     let S:=L.sc' (m+2) (m+1) m
     let eIso:L.homology (m+1) ≅ S.homology :=
       L.isoSc' (m+2) (m+1) m (by simp) (by simp)
         |> fun e=>ShortComplex.homologyMapIso e
     let eS:(S.homology:Type) ≃ₗ[k]
         (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
       S.moduleCatHomologyIso.toLinearEquiv
     have hker:LinearMap.ker S.g.hom=(SingCpx k M).Z (m+1):=by
       change LinearMap.ker (L.d (m+1) m).hom=LinearMap.ker (_cU k M m)
       dsimp only [L];rw [ChainComplex.of_d];rfl
     have hfd:∀ z,(S.moduleCatToCycles z).1=(SingCpx k M).d (m+1) z:=fun z=>by
       change (L.d (m+2) (m+1)).hom z=_cU k M (m+1) z
       rw [show L.d (m+2) (m+1)=ModuleCat.ofHom (_cU k M (m+1)) from by dsimp only [L];exact ChainComplex.of_d _ _ _];rfl
     let eQ:(LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) ≃ₗ[k] SingH k (m+1) M :=
       Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hker) (by
         ext ⟨x,hx⟩
         simp only [Submodule.mem_map,LinearMap.mem_range,Submodule.mem_comap,
           Submodule.coe_subtype]
         constructor
         · rintro ⟨⟨a,ha⟩,⟨y,hy⟩,heq⟩
           exact ⟨y,(hfd y).symm.trans ((congrArg Subtype.val hy).trans (congrArg Subtype.val heq))⟩
         · rintro ⟨y,hy⟩
           have hmem:x ∈ LinearMap.ker S.g.hom:=by rw [hker];exact hx
           exact ⟨⟨x,hmem⟩,⟨y,Subtype.ext ((hfd y).trans hy)⟩,rfl⟩)
     eIso.toLinearEquiv.trans (eS.trans eQ)
 exact e1.trans (eRest i)
lemma _z (k:Type) [Field k] (i : ℕ) (M:Type) [TopologicalSpace M] :
   Module.finrank k (((singularHomologyFunctor (ModuleCat k) i).obj (ModuleCat.of k k)).obj
     (TopCat.of M)) =
   Module.finrank k (SingH k i M) :=
 LinearEquiv.finrank_eq (_ax k i M)
end Bridge
abbrev F2:Type:=ZMod 2
@[simp] lemma neg_one_F2:(-1:F2)=1:=by decide
@[simp] lemma neg_F2 (x:F2) : -x=x:=by
 have : -x=(-1:F2) * x:=by ring
 rw [this,neg_one_F2,one_mul]
@[simp] lemma sub_eq_add_F2 (x y:F2):x - y=x+y:=by
 rw [sub_eq_add_neg,neg_F2]
@[simp] lemma neg_one_pow_F2 (k : ℕ):(-1:F2) ^ k=1:=by simp
lemma _bK {V : Type} [AddCommGroup V] [Module F2 V] (x : V) : x + x = 0 := by
 have h:(2:F2) • x=0:=by rw [show (2:F2)=0 by decide,zero_smul]
 simpa [two_smul] using h
lemma _a9 {V : Type} [AddCommGroup V] [Module F2 V] (x : V) : -x = x :=
 (eq_neg_of_add_eq_zero_left (_bK x)).symm
lemma _aA {V : Type} [AddCommGroup V] [Module F2 V] (x y : V) : x - y = x + y := by
 rw [sub_eq_add_neg,_a9]
noncomputable def _b8 (p q : ℕ):C(stdSimplex ℝ (Fin (p+1)),stdSimplex ℝ (Fin (p+q+1))) :=
 ⟨stdSimplex.map (fun i:Fin (p+1)=>⟨i.val,by omega⟩),
  stdSimplex.continuous_map _⟩
noncomputable def _cj (p q : ℕ):C(stdSimplex ℝ (Fin (q+1)),stdSimplex ℝ (Fin (p+q+1))) :=
 ⟨stdSimplex.map (fun j:Fin (q+1)=>⟨p+j.val,by omega⟩),
  stdSimplex.continuous_map _⟩
noncomputable def _cD (X:Type) [TopologicalSpace X] (p : ℕ) :
   (C(stdSimplex ℝ (Fin (p+2)),X) →₀ F2) →ₗ[F2]
   (C(stdSimplex ℝ (Fin (p+1)),X) →₀ F2) :=
 Finsupp.linearCombination F2 fun σ =>
   ∑ i:Fin (p+2),Finsupp.single (σ.comp ⟨stdSimplex.map i.succAbove,stdSimplex.continuous_map _⟩) (1:F2)
noncomputable def _cM (X:Type) [TopologicalSpace X] (p q : ℕ) :
   (C(stdSimplex ℝ (Fin (p+q+1)),X) →₀ F2) →ₗ[F2]
   ((C(stdSimplex ℝ (Fin (q+1)),X) →₀ F2) →ₗ[F2] F2) →ₗ[F2]
   (C(stdSimplex ℝ (Fin (p+1)),X) →₀ F2) :=
 Finsupp.linearCombination F2 fun σ =>
   { toFun := fun α =>
       α (Finsupp.single (σ.comp (_cj p q)) (1:F2)) •
         Finsupp.single (σ.comp (_b8 p q)) (1:F2)
     map_add':=fun α β => by simp [add_smul]
     map_smul':=fun r α => by simp [mul_smul] }
lemma _by (X:Type) [TopologicalSpace X] (p q : ℕ)
   (σ : C(stdSimplex ℝ (Fin (p+q+1)),X))
   (α : (C(stdSimplex ℝ (Fin (q+1)),X) →₀ F2) →ₗ[F2] F2) :
   _cM X p q (Finsupp.single σ (1:F2)) α =
   α (Finsupp.single (σ.comp (_cj p q)) (1:F2)) •
     Finsupp.single (σ.comp (_b8 p q)) (1:F2):=by
 simp [_cM]
lemma _a2 (X:Type) [TopologicalSpace X] (n : ℕ)
   (c:C(stdSimplex ℝ (Fin (0+n+1)),X) →₀ F2)
   (α : (C(stdSimplex ℝ (Fin (n+1)),X) →₀ F2) →ₗ[F2] F2) :
   Finsupp.linearCombination F2 (fun _=>(1:F2)) (_cM X 0 n c α) =
   α (Finsupp.lmapDomain F2 F2 (fun σ => σ.comp (_cj 0 n)) c):=by
 have hL:(Finsupp.linearCombination F2 (fun _=>(1:F2))).comp
     ((LinearMap.flip (_cM X 0 n)) α) =
     α.comp (Finsupp.lmapDomain F2 F2 (fun σ => σ.comp (_cj 0 n))):=by
   apply Finsupp.lhom_ext';intro σ;apply LinearMap.ext;intro r
   simp only [LinearMap.comp_apply,LinearMap.flip_apply,Finsupp.lsingle_apply,
     Finsupp.lmapDomain_apply]
   have hsm:Finsupp.single σ r=r • Finsupp.single σ (1:F2):=by
     rw [Finsupp.smul_single,smul_eq_mul,mul_one]
   rw [hsm,map_smul,LinearMap.smul_apply,_by,map_smul,
       Finsupp.mapDomain_smul,Finsupp.mapDomain_single,map_smul]
   simp [Finsupp.linearCombination_single,smul_eq_mul]
   rw [show Finsupp.single (σ.comp (_cj 0 n)) r=r • Finsupp.single (σ.comp (_cj 0 n)) (1:F2) by
     rw [Finsupp.smul_single,smul_eq_mul,mul_one],map_smul,smul_eq_mul]
 exact _lCF hL c
lemma _O {a b c : ℕ} (g : Fin b → Fin c) (f : Fin a → Fin b)
   (h:Fin a → Fin c) (hfg:∀ x,(g (f x)).val=(h x).val) (s:stdSimplex ℝ (Fin a)) :
   stdSimplex.map g (stdSimplex.map f s)=stdSimplex.map h s:=by
 rw [stdSimplex.map_comp_apply]
 have heq:g ∘ f=h:=funext fun x=>Fin.ext (hfg x)
 rw [heq]
lemma _0 (X:Type) [TopologicalSpace X] (p q : ℕ)
   (σ : C(stdSimplex ℝ (Fin (p+1+q+1)),X))
   (α : (C(stdSimplex ℝ (Fin (q+1)),X) →₀ F2) →ₗ[F2] F2) :
   let reidx1:C(stdSimplex ℝ (Fin (p+q+2)),X) :=
     σ.comp ⟨stdSimplex.map (finCongr (by omega)),stdSimplex.continuous_map _⟩
   let reidx2:C(stdSimplex ℝ (Fin (p+(q+1)+1)),X) :=
     σ.comp ⟨stdSimplex.map (finCongr (by omega)),stdSimplex.continuous_map _⟩
   _cD X p (_cM X (p+1) q (Finsupp.single σ (1:F2)) α) =
   _cM X p q (_cD X (p+q) (Finsupp.single reidx1 (1:F2))) α +
   _cM X p (q+1) (Finsupp.single reidx2 (1:F2)) (α.comp (_cD X q)):=by
 intro reidx1 reidx2
 rw [_by,map_smul,_cD,Finsupp.linearCombination_single,one_smul,
     Finset.smul_sum,_cD,Finsupp.linearCombination_single,one_smul,
     map_sum,LinearMap.sum_apply,_by]
 simp only [LinearMap.comp_apply,_cD,Finsupp.linearCombination_single,one_smul,
   map_sum,Finset.sum_smul]
 have hL:(∑ i:Fin (p+2),
     α (Finsupp.single (σ.comp (_cj (p+1) q)) (1:F2)) •
       Finsupp.single ((σ.comp (_b8 (p+1) q)).comp ⟨stdSimplex.map i.succAbove,stdSimplex.continuous_map _⟩) (1:F2)) =
   (∑ i:Fin (p+1),
     α (Finsupp.single (σ.comp (_cj (p+1) q)) (1:F2)) •
       Finsupp.single ((σ.comp (_b8 (p+1) q)).comp ⟨stdSimplex.map i.castSucc.succAbove,stdSimplex.continuous_map _⟩) (1:F2)) +
   α (Finsupp.single (σ.comp (_cj (p+1) q)) (1:F2)) •
     Finsupp.single ((σ.comp (_b8 (p+1) q)).comp ⟨stdSimplex.map (Fin.last (p+1)).succAbove,stdSimplex.continuous_map _⟩) (1:F2) :=
   Fin.sum_univ_castSucc _
 have hM:(∑ i:Fin (p+q+2),
     _cM X p q (Finsupp.single (reidx1.comp ⟨stdSimplex.map i.succAbove,stdSimplex.continuous_map _⟩) (1:F2)) α) =
   (∑ i:Fin (p+1),
     _cM X p q (Finsupp.single (reidx1.comp ⟨stdSimplex.map (⟨i.val,by omega⟩:Fin (p+q+2)).succAbove,stdSimplex.continuous_map _⟩) (1:F2)) α) +
   (∑ j:Fin (q+1),
     _cM X p q (Finsupp.single (reidx1.comp ⟨stdSimplex.map (⟨p+1+j.val,by omega⟩:Fin (p+q+2)).succAbove,stdSimplex.continuous_map _⟩) (1:F2)) α):=by
   have heq:(p+1)+(q+1)=p+q+2:=by omega
   rw [← Equiv.sum_comp (finSumFinEquiv.trans (finCongr heq))]
   rw [Fintype.sum_sum_type];congr 1
 have hR:(∑ j:Fin (q+2),
     α (Finsupp.single ((reidx2.comp (_cj p (q+1))).comp ⟨stdSimplex.map j.succAbove,stdSimplex.continuous_map _⟩) (1:F2)) •
     Finsupp.single (reidx2.comp (_b8 p (q+1))) (1:F2)) =
   α (Finsupp.single ((reidx2.comp (_cj p (q+1))).comp ⟨stdSimplex.map (0:Fin (q+2)).succAbove,stdSimplex.continuous_map _⟩) (1:F2)) •
     Finsupp.single (reidx2.comp (_b8 p (q+1))) (1:F2) +
   (∑ j:Fin (q+1),
     α (Finsupp.single ((reidx2.comp (_cj p (q+1))).comp ⟨stdSimplex.map j.succ.succAbove,stdSimplex.continuous_map _⟩) (1:F2)) •
     Finsupp.single (reidx2.comp (_b8 p (q+1))) (1:F2)) :=
   Fin.sum_univ_succ _
 rw [hL,hM,hR]
 have hB1:∀ i:Fin (p+1),
     α (Finsupp.single (σ.comp (_cj (p+1) q)) (1:F2)) •
       Finsupp.single ((σ.comp (_b8 (p+1) q)).comp ⟨stdSimplex.map i.castSucc.succAbove,stdSimplex.continuous_map _⟩) (1:F2) =
     _cM X p q (Finsupp.single (reidx1.comp ⟨stdSimplex.map (⟨i.val,by omega⟩:Fin (p+q+2)).succAbove,stdSimplex.continuous_map _⟩) (1:F2)) α := by
   intro i;rw [_by];congr 1
   · congr 1;congr 1;ext t;dsimp [_cj,reidx1]
     apply congrArg σ
     rw [_O (finCongr _) (⟨i.val,by omega⟩:Fin (p+q+2)).succAbove
       (fun a:Fin (p+q+1)=>⟨((⟨i.val,by omega⟩:Fin (p+q+2)).succAbove a).val,by omega⟩)
       (fun _=>rfl)]
     rw [_O _ _ (fun a:Fin (q+1)=>⟨p+1+a.val,by omega⟩) (fun a=>by
       dsimp [Fin.succAbove];split_ifs with h <;> simp_all [Fin.lt_def] <;> omega)]
   · congr 1;ext t;dsimp [_b8,reidx1]
     apply congrArg σ
     rw [_O (finCongr _) (⟨i.val,by omega⟩:Fin (p+q+2)).succAbove
       (fun a:Fin (p+q+1)=>⟨((⟨i.val,by omega⟩:Fin (p+q+2)).succAbove a).val,by omega⟩)
       (fun _=>rfl)]
     rw [_O _ i.castSucc.succAbove
       (fun a:Fin (p+1)=>⟨(i.castSucc.succAbove a).val,by omega⟩) (fun _=>rfl)]
     rw [_O _ _
       (fun a:Fin (p+1)=>⟨(i.castSucc.succAbove a).val,by omega⟩) (fun a=>by
         dsimp [Fin.succAbove]
         by_cases h1:a.val < i.val
         · have ha:a.castSucc < i.castSucc:=h1
           have hb:a < i:=h1
           simp [ha,hb]
         · have ha:¬ a.castSucc < i.castSucc:=h1
           have hb:¬ a < i:=h1
           simp [ha,hb])]
 have hBmid1:(σ.comp (_b8 (p+1) q)).comp ⟨stdSimplex.map (Fin.last (p+1)).succAbove,stdSimplex.continuous_map _⟩ =
     reidx2.comp (_b8 p (q+1)):=by
   ext t;dsimp [_b8,reidx2];apply congrArg σ
   have h1:(stdSimplex.map (fun i:Fin (p+2)=>(⟨i.val,by omega⟩:Fin (p+1+q+1))))
       (stdSimplex.map (Fin.last (p+1)).succAbove t) =
     stdSimplex.map (fun a:Fin (p+1)=>(⟨a.val,by omega⟩:Fin (p+1+q+1))) t :=
     _O _ _ _ (fun a=>by simp [Fin.succAbove_last]) t
   have h2:(stdSimplex.map (finCongr (by omega:p+(q+1)+1=p+1+q+1)))
       (stdSimplex.map (fun a:Fin (p+1)=>(⟨a.val,by omega⟩:Fin (p+(q+1)+1))) t) =
     stdSimplex.map (fun a:Fin (p+1)=>(⟨a.val,by omega⟩:Fin (p+1+q+1))) t :=
     _O _ _ _ (fun _=>rfl) t
   exact h1.trans h2.symm
 have hBmid2 : σ.comp (_cj (p+1) q) =
     (reidx2.comp (_cj p (q+1))).comp ⟨stdSimplex.map (0:Fin (q+2)).succAbove,stdSimplex.continuous_map _⟩:=by
   ext t;dsimp [_cj,reidx2];apply congrArg σ
   rw [_O (finCongr (by omega:p+(q+1)+1=p+1+q+1))
     (fun a:Fin (q+2)=>(⟨p+a.val,by omega⟩:Fin (p+(q+1)+1)))
     (fun a:Fin (q+2)=>(⟨p+a.val,by omega⟩:Fin (p+1+q+1))) (fun _=>rfl)]
   have hRHS:stdSimplex.map (fun a:Fin (q+2)=>(⟨p+a.val,by omega⟩:Fin (p+1+q+1)))
       (stdSimplex.map Fin.succ t) =
     stdSimplex.map (fun j:Fin (q+1)=>(⟨p+1+j.val,by omega⟩:Fin (p+1+q+1))) t :=
     _O _ _ _ (fun a=>by simp only [Fin.val_succ];omega) t
   have hsucc:(⟨stdSimplex.map (0:Fin (q+2)).succAbove,stdSimplex.continuous_map _⟩ :
       C(stdSimplex ℝ (Fin (q+1)),stdSimplex ℝ (Fin (q+2)))) t=stdSimplex.map Fin.succ t:=by
     change stdSimplex.map (0:Fin (q+2)).succAbove t=stdSimplex.map Fin.succ t
     congr 1
   exact hRHS.symm.trans (congrArg (stdSimplex.map (fun a:Fin (q+2)=>(⟨p+a.val,by omega⟩:Fin (p+1+q+1)))) hsucc.symm)
 have hB3:∀ j:Fin (q+1),
     _cM X p q (Finsupp.single (reidx1.comp ⟨stdSimplex.map (⟨p+1+j.val,by omega⟩:Fin (p+q+2)).succAbove,stdSimplex.continuous_map _⟩) (1:F2)) α =
     α (Finsupp.single ((reidx2.comp (_cj p (q+1))).comp ⟨stdSimplex.map j.succ.succAbove,stdSimplex.continuous_map _⟩) (1:F2)) •
     Finsupp.single (reidx2.comp (_b8 p (q+1))) (1:F2):=by
   intro j;rw [_by];congr 1
   · congr 1;congr 1;ext t;dsimp [_cj,reidx1,reidx2];apply congrArg σ
     rw [_O (finCongr _) (⟨p+1+j.val,by omega⟩:Fin (p+q+2)).succAbove
       (fun a:Fin (p+q+1)=>⟨((⟨p+1+j.val,by omega⟩:Fin (p+q+2)).succAbove a).val,by omega⟩)
       (fun _=>rfl)]
     rw [_O (finCongr _) _ (fun a:Fin (q+2)=>⟨p+a.val,by omega⟩) (fun _=>rfl)]
     rw [_O _ _ (fun a:Fin (q+1)=>⟨p+(j.succ.succAbove a).val,by omega⟩) (fun a=>by
       dsimp [Fin.succAbove]
       split_ifs with h1 h2 h3
       · rfl
       · exfalso;rw [Fin.lt_def] at h1 h2;simp only [Fin.val_castSucc,Fin.val_succ] at h1 h2;omega
       · exfalso;rw [Fin.lt_def] at h1 h3;simp only [Fin.val_castSucc,Fin.val_succ] at h1 h3;omega
       · simp;omega)]
     rw [_O _ _ (fun a:Fin (q+1)=>⟨p+(j.succ.succAbove a).val,by omega⟩) (fun _=>rfl)]
   · congr 1;ext t;dsimp [_b8,reidx1,reidx2];apply congrArg σ
     rw [_O (finCongr _) (⟨p+1+j.val,by omega⟩:Fin (p+q+2)).succAbove
       (fun a:Fin (p+q+1)=>⟨((⟨p+1+j.val,by omega⟩:Fin (p+q+2)).succAbove a).val,by omega⟩)
       (fun _=>rfl)]
     rw [_O _ _ (fun a:Fin (p+1)=>⟨a.val,by omega⟩) (fun a=>by
       dsimp [Fin.succAbove]
       split_ifs with h1
       · rfl
       · exfalso;simp [Fin.lt_def] at h1;omega)]
     rw [_O _ _ (fun a:Fin (p+1)=>⟨a.val,by omega⟩) (fun _=>rfl)]
 have hS1:(∑ i:Fin (p+1),
     α (Finsupp.single (σ.comp (_cj (p+1) q)) (1:F2)) •
       Finsupp.single ((σ.comp (_b8 (p+1) q)).comp ⟨stdSimplex.map i.castSucc.succAbove,stdSimplex.continuous_map _⟩) (1:F2)) =
     ∑ i:Fin (p+1),
       _cM X p q (Finsupp.single (reidx1.comp ⟨stdSimplex.map (⟨i.val,by omega⟩:Fin (p+q+2)).succAbove,stdSimplex.continuous_map _⟩) (1:F2)) α :=
   Finset.sum_congr rfl fun i _=>hB1 i
 have hS3:(∑ j:Fin (q+1),
     _cM X p q (Finsupp.single (reidx1.comp ⟨stdSimplex.map (⟨p+1+j.val,by omega⟩:Fin (p+q+2)).succAbove,stdSimplex.continuous_map _⟩) (1:F2)) α) =
     ∑ j:Fin (q+1),
       α (Finsupp.single ((reidx2.comp (_cj p (q+1))).comp ⟨stdSimplex.map j.succ.succAbove,stdSimplex.continuous_map _⟩) (1:F2)) •
       Finsupp.single (reidx2.comp (_b8 p (q+1))) (1:F2) :=
   Finset.sum_congr rfl fun j _=>hB3 j
 rw [hS1,hS3,hBmid1,hBmid2]
 generalize (∑ i:Fin (p+1),_cM X p q (Finsupp.single (reidx1.comp ⟨stdSimplex.map (⟨i.val,by omega⟩:Fin (p+q+2)).succAbove,stdSimplex.continuous_map _⟩) (1:F2)) α)=X1
 generalize (α (Finsupp.single ((reidx2.comp (_cj p (q+1))).comp ⟨stdSimplex.map (0:Fin (q+2)).succAbove,stdSimplex.continuous_map _⟩) (1:F2)) •
   Finsupp.single (reidx2.comp (_b8 p (q+1))) (1:F2))=X2
 generalize (∑ j:Fin (q+1),α (Finsupp.single ((reidx2.comp (_cj p (q+1))).comp ⟨stdSimplex.map j.succ.succAbove,stdSimplex.continuous_map _⟩) (1:F2)) •
   Finsupp.single (reidx2.comp (_b8 p (q+1))) (1:F2))=X3
 calc X1+X2=X1+(X3+X3)+X2:=by rw [_bK X3,add_zero]
   _=(X1+X3)+(X2+X3):=by abel
section EulerAndVanishing
lemma _K {n : ℕ} {W : Set (_cE n)} (hWconv : Convex ℝ W) (hWne : W.Nonempty) :
   ContractibleSpace W:=by
 rcases hWne with ⟨x₀,hx₀⟩
 refine ⟨⟨{
   toFun:=ContinuousMap.const _ ()
   invFun:=ContinuousMap.const _ ⟨x₀,hx₀⟩
   left_inv := ⟨{
     toFun:=fun tx =>
       ⟨(1 - (tx.1 : ℝ)) • x₀ + (tx.1 : ℝ) • tx.2.1,
        hWconv hx₀ tx.2.2 (by linarith [tx.1.2.2]) tx.1.2.1 (by ring)⟩
     continuous_toFun :=
       ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const
         |>.add ((continuous_subtype_val.comp continuous_fst).smul
           (continuous_subtype_val.comp continuous_snd))).subtype_mk _
     map_zero_left:=fun x=>Subtype.ext (by simp)
     map_one_left:=fun x=>Subtype.ext (by simp) }⟩
   right_inv:=ContinuousMap.Homotopic.refl _ }⟩⟩
lemma GoodCover.inter_U_contractible {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
   [ChartedSpace (_cE n) M] (G:GoodCover n M) (I:Finset (Fin G.m))
   (hIne:I.Nonempty) (hne:(⋂ i ∈ I,G.U i).Nonempty) :
   ContractibleSpace (⋂ i ∈ I,G.U i):=by
 rcases hIne with ⟨i₀,hi₀⟩
 let φ := chartAt (_cE n) (G.base i₀)
 let W := φ '' (⋂ i ∈ I,G.U i)
 have ⟨_,hWconv,_⟩:=G.chart_image_inter_U_convex_open I i₀ hi₀
 have hsub:(⋂ i ∈ I,G.U i) ⊆ φ.source :=
   le_trans (Set.biInter_subset_of_mem hi₀) (G.U_subset_source i₀)
 have hWne:W.Nonempty:=hne.image φ
 haveI:ContractibleSpace W:=_K hWconv hWne
 let e:(⋂ i ∈ I,G.U i:Set M) ≃ₜ W :=
   { toFun := fun x => ⟨φ x.1, ⟨x.1, x.2, rfl⟩⟩
     invFun:=fun y=>⟨φ.symm y.1,by
       rcases y.2 with ⟨x,hx,hxy⟩
       rw [← hxy,φ.left_inv (hsub hx)];exact hx⟩
     left_inv:=fun x=>Subtype.ext (φ.left_inv (hsub x.2))
     right_inv:=fun y=>Subtype.ext (by
       rcases y.2 with ⟨x,hx,hxy⟩
       change φ (φ.symm y.1)=y.1
       rw [← hxy];exact φ.right_inv (φ.map_source (hsub hx)))
     continuous_toFun:=(φ.continuousOn.comp_continuous continuous_subtype_val (fun x=>hsub x.2)).subtype_mk _
     continuous_invFun:=(φ.symm.continuousOn.comp_continuous continuous_subtype_val (fun y=>by
       rcases y.2 with ⟨x,hx,hxy⟩;rw [← hxy];exact φ.map_source (hsub hx))).subtype_mk
       (fun y=>by rcases y.2 with ⟨x,hx,hxy⟩;change φ.symm y.1 ∈ _;rw [← hxy,φ.left_inv (hsub hx)];exact hx) }
 exact e.contractibleSpace_iff.mpr inferInstance
lemma GoodCover.compact_convex_exhaustion {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
   [ChartedSpace (_cE n) M] (G:GoodCover n M) (I:Finset (Fin G.m))
   (i₀ : Fin G.m) (hi₀ : i₀ ∈ I) {S : Set M} (hSc : IsCompact S)
   (hSsub:S ⊆ ⋂ i ∈ I,G.U i) :
   ∃ K:Set M,IsCompact K ∧ S ⊆ K ∧ K ⊆ ⋂ i ∈ I,G.U i ∧
     Convex ℝ (chartAt (_cE n) (G.base i₀) '' K):=by
 by_cases hSne:S.Nonempty
 · have hrad:∀ i ∈ I,∃ r' : ℝ,0 < r' ∧ r' < G.radius i ∧
       ∀ x ∈ S,dist (chartAt (_cE n) (G.base i) x) (G.center i) ≤ r':=by
     intro i hi
     have hSi:S ⊆ G.U i:=le_trans hSsub (Set.biInter_subset_of_mem hi)
     have hcont:ContinuousOn (fun x=>dist (chartAt (_cE n) (G.base i) x) (G.center i)) S :=
       continuous_dist.comp_continuousOn
         (((chartAt (_cE n) (G.base i)).continuousOn.mono (le_trans hSi (G.U_subset_source i))).prodMk
           continuousOn_const)
     obtain ⟨xmax,hxmax,hmax⟩:=hSc.exists_isMaxOn hSne hcont
     have hlt:dist (chartAt (_cE n) (G.base i) xmax) (G.center i) < G.radius i:=by
       have:=hSi hxmax;rw [G.U_eq_preimage] at this;exact Metric.mem_ball.mp this.2
     refine ⟨(dist (chartAt (_cE n) (G.base i) xmax) (G.center i)+G.radius i) / 2,
       by linarith [dist_nonneg (x:=chartAt (_cE n) (G.base i) xmax) (y:=G.center i),G.radius_pos i],
       by linarith,
       fun x hx=>le_trans (hmax hx) (by linarith)⟩
   classical
   let rOf (i:Fin G.m) : ℝ := if hi:i ∈ I then (hrad i hi).choose else G.radius i / 2
   have hr_pos:∀ i,0 < rOf i:=fun i=>by
     dsimp [rOf];split_ifs with hi
     · exact (hrad i hi).choose_spec.1
     · exact half_pos (G.radius_pos i)
   have hr_lt:∀ i,rOf i < G.radius i:=fun i=>by
     dsimp [rOf];split_ifs with hi
     · exact (hrad i hi).choose_spec.2.1
     · exact half_lt_self (G.radius_pos i)
   have hr_sub:∀ i ∈ I,∀ x ∈ S,dist (chartAt (_cE n) (G.base i) x) (G.center i) ≤ rOf i:=by
     intro i hi x hx;dsimp [rOf];rw [dif_pos hi];exact (hrad i hi).choose_spec.2.2 x hx
   let B (i:Fin G.m):Set M :=
     (chartAt (_cE n) (G.base i)).symm '' Metric.closedBall (G.center i) (rOf i)
   have hB_sub_U:∀ i,B i ⊆ G.U i:=by
     rintro i _ ⟨y,hy,rfl⟩;exact ⟨y,Metric.closedBall_subset_ball (hr_lt i) hy,rfl⟩
   have hB_comp:∀ i,IsCompact (B i):=fun i =>
     (isCompact_closedBall _ _).image_of_continuousOn
       ((chartAt (_cE n) (G.base i)).symm.continuousOn.mono
         (le_trans (Metric.closedBall_subset_ball (hr_lt i)) (G.ball_subset_target i)))
   let K:Set M := ⋂ i ∈ I,B i
   have hKc:IsCompact K:=by
     have heq:K=B i₀ ∩ ⋂ i ∈ I.erase i₀,B i:=by
       ext x;simp only [K,Set.mem_iInter,Set.mem_inter_iff,Finset.mem_erase]
       constructor
       · intro h;exact ⟨h i₀ hi₀,fun i ⟨_,hi⟩=>h i hi⟩
       · rintro ⟨h0,hr⟩ i hi;by_cases he:i=i₀ <;> [exact he ▸ h0;exact hr i ⟨he,hi⟩]
     rw [heq]
     exact (hB_comp i₀).inter_right (isClosed_biInter fun i _=>(hB_comp i).isClosed)
   have hSK:S ⊆ K:=fun x hx=>Set.mem_iInter₂.mpr fun i hi=>by
     have hxs:x ∈ (chartAt (_cE n) (G.base i)).source :=
       G.U_subset_source i (Set.mem_iInter₂.mp (hSsub hx) i hi)
     exact ⟨chartAt (_cE n) (G.base i) x,Metric.mem_closedBall.mpr (hr_sub i hi x hx),
       (chartAt (_cE n) (G.base i)).left_inv hxs⟩
   have hKU:K ⊆ ⋂ i ∈ I,G.U i:=fun x hx =>
     Set.mem_iInter₂.mpr fun i hi=>hB_sub_U i (Set.mem_iInter₂.mp hx i hi)
   have hKconv:Convex ℝ (chartAt (_cE n) (G.base i₀) '' K):=by
     have heq:chartAt (_cE n) (G.base i₀) '' K =
         (chartAt (_cE n) (G.base i₀) '' (⋂ i ∈ I,G.U i)) ∩
         ⋂ i ∈ I,(G.aff_transition i₀ i).choose ⁻¹' Metric.closedBall (G.center i) (rOf i):=by
       ext y;constructor
       · rintro ⟨x,hxK,rfl⟩
         have hxU:=hKU hxK
         refine ⟨⟨x,hxU,rfl⟩,Set.mem_iInter₂.mpr fun i hi => ?_⟩
         have hxi₀ : x ∈ G.U i₀ := Set.mem_iInter₂.mp hxU i₀ hi₀
         have hxi:x ∈ G.U i:=Set.mem_iInter₂.mp hxU i hi
         have ha:=(G.aff_transition i₀ i).choose_spec x ⟨hxi₀,hxi⟩
         change (G.aff_transition i₀ i).choose (chartAt (_cE n) (G.base i₀) x) ∈
           Metric.closedBall (G.center i) (rOf i)
         rw [← ha]
         rcases Set.mem_iInter₂.mp hxK i hi with ⟨z,hz,hzx⟩
         rw [← hzx,(chartAt (_cE n) (G.base i)).right_inv
           (G.ball_subset_target i (Metric.closedBall_subset_ball (hr_lt i) hz))]
         exact hz
       · rintro ⟨⟨x,hxU,rfl⟩,hyI⟩
         refine ⟨x,Set.mem_iInter₂.mpr fun i hi => ?_,rfl⟩
         have hxi₀ : x ∈ G.U i₀ := Set.mem_iInter₂.mp hxU i₀ hi₀
         have hxi:x ∈ G.U i:=Set.mem_iInter₂.mp hxU i hi
         have ha:=(G.aff_transition i₀ i).choose_spec x ⟨hxi₀,hxi⟩
         have hmem:chartAt (_cE n) (G.base i) x ∈ Metric.closedBall (G.center i) (rOf i):=by
           rw [ha];exact Set.mem_iInter₂.mp hyI i hi
         exact ⟨chartAt (_cE n) (G.base i) x,hmem,
           (chartAt (_cE n) (G.base i)).left_inv (G.U_subset_source i hxi)⟩
     rw [heq]
     exact (G.chart_image_inter_U_convex_open I i₀ hi₀).2.1.inter
       (convex_iInter fun i=>convex_iInter fun _ =>
         (convex_closedBall _ _).affine_preimage (G.aff_transition i₀ i).choose.toAffineMap)
   exact ⟨K,hKc,hSK,hKU,hKconv⟩
 · rw [Set.not_nonempty_iff_eq_empty.mp hSne]
   exact ⟨∅,isCompact_empty,Set.empty_subset _,Set.empty_subset _,by rw [Set.image_empty];exact convex_empty⟩
noncomputable def _cm (k:Type) [Field k] (N : ℕ) (X:Type) [TopologicalSpace X] : ℤ :=
 ∑ i ∈ Finset.range N,(-1 : ℤ) ^ i * (Module.finrank k (SingH k i X) : ℤ)
noncomputable def _bl {M ι : Type} (I : Finset ι) (U : ι → Set M) : ℤ := by
 classical
 exact ∑ S ∈ I.powerset,
   if S.Nonempty ∧ (⋂ i ∈ S,U i).Nonempty then (-1 : ℤ) ^ (S.card - 1) else 0
lemma _1 {M ι : Type} [DecidableEq ι] (j : ι) (I : Finset ι) (hj : j ∉ I)
   (U : ι → Set M) [Decidable (U j).Nonempty] :
   _bl (insert j I) U =
   (if (U j).Nonempty then (1 : ℤ) else 0) +
   _bl I U -
   _bl I (fun i=>U j ∩ U i):=by
 classical
 dsimp [_bl]
 rw [Finset.powerset_insert,Finset.sum_union]
 · have himg:∑ S ∈ I.powerset.image (insert j),
       (if S.Nonempty ∧ (⋂ i ∈ S,U i).Nonempty then (-1 : ℤ) ^ (S.card - 1) else 0) =
     ∑ T ∈ I.powerset,
       (if (insert j T).Nonempty ∧ (⋂ i ∈ insert j T,U i).Nonempty
        then (-1 : ℤ) ^ ((insert j T).card - 1) else 0) :=
     Finset.sum_image fun A hA B hB hAB=>by
       have hjA:j ∉ A:=fun h=>hj (Finset.mem_powerset.mp hA h)
       have hjB:j ∉ B:=fun h=>hj (Finset.mem_powerset.mp hB h)
       have:=congrArg (fun S=>S.erase j) hAB
       simpa [Finset.erase_insert hjA,Finset.erase_insert hjB] using this
   rw [himg]
   have hsplit_eq:(∑ T ∈ I.powerset,
       (if (insert j T).Nonempty ∧ (⋂ i ∈ insert j T,U i).Nonempty
        then (-1 : ℤ) ^ ((insert j T).card - 1) else 0)) =
     (if (U j).Nonempty then (1 : ℤ) else 0) -
     (∑ T ∈ I.powerset,
       if T.Nonempty ∧ (⋂ i ∈ T,U j ∩ U i).Nonempty then (-1 : ℤ) ^ (T.card - 1) else 0):=by
     have hterm:∀ T ∈ I.powerset,
         (if (insert j T).Nonempty ∧ (⋂ i ∈ insert j T,U i).Nonempty
          then (-1 : ℤ) ^ ((insert j T).card - 1) else 0) =
         (if T = ∅ then (if (U j).Nonempty then (1 : ℤ) else 0) else 0) -
         (if T.Nonempty ∧ (⋂ i ∈ T,U j ∩ U i).Nonempty then (-1 : ℤ) ^ (T.card - 1) else 0):=by
       intro T hT
       by_cases hTe:T = ∅
       · subst hTe;simp
       · have hTne:T.Nonempty:=Finset.nonempty_iff_ne_empty.mpr hTe
         have hjT:j ∉ T:=fun h=>hj (Finset.mem_powerset.mp hT h)
         have hcard:(insert j T).card - 1=(T.card - 1)+1:=by
           rw [Finset.card_insert_of_notMem hjT];have:=hTne.card_pos;omega
         have hinter:(⋂ i ∈ insert j T,U i)=(⋂ i ∈ T,U j ∩ U i):=by
           ext x;simp only [Set.mem_iInter,Set.mem_inter_iff,Finset.mem_insert]
           constructor
           · intro h i hi;exact ⟨h j (Or.inl rfl),h i (Or.inr hi)⟩
           · intro h i hi;rcases hi with rfl | hi
             · rcases hTne with ⟨i0,hi0⟩;exact (h i0 hi0).1
             · exact (h i hi).2
         rw [if_neg hTe,zero_sub]
         simp only [Finset.insert_nonempty,true_and,hTne,hinter,hcard,pow_succ,mul_neg_one]
         split_ifs <;> ring
     rw [Finset.sum_congr rfl hterm,Finset.sum_sub_distrib,Finset.sum_ite_eq']
     simp
   linarith
 · rw [Finset.disjoint_left];intro S hS1 hS2
   rcases Finset.mem_image.mp hS2 with ⟨T,_,rfl⟩
   exact hj (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self j T))
noncomputable def _bH (k : Type) [Field k] {X : Type} [TopologicalSpace X]
   (W:Set X) (i : ℕ):(_bI k W).toCpx.H i ≃ₗ[k] SingH k i W :=
 (LinearEquiv.ofBijective ((_bG k W).mapH i) (by
   have hbij:=_Q k W
   constructor
   · intro a b hab
     induction a using Cpx.H_ind with | h x hx =>
     induction b using Cpx.H_ind with | h y hy =>
     rw [Cpx.Hom.mapH_mkH,Cpx.Hom.mapH_mkH] at hab;rw [Cpx.mkH_eq_mkH_iff] at hab ⊢
     rcases hab with ⟨w,hw⟩;rcases (hbij (i+1)).2 w with ⟨v,hv⟩
     exact ⟨v,(hbij i).1 (by rw [(_bG k W).comm i,hv,hw,map_sub])⟩
   · intro c
     induction c using Cpx.H_ind with | h x hx =>
     rcases (hbij i).2 x with ⟨y,hy⟩
     have hyZ:y ∈ (SingCpx k W).Z i:=by
       cases i with
       | zero=>trivial
       | succ r=>exact (hbij r).1 (by rw [(_bG k W).comm r,hy,hx,map_zero])
     exact ⟨(SingCpx k W).mkH i y hyZ,by rw [Cpx.Hom.mapH_mkH];congr 1⟩)).symm
theorem _u (k : Type) [Field k] {M ι : Type} [TopologicalSpace M]
   [DecidableEq ι] :
   ∀ (I:Finset ι) (U : ι → Set M),
     (∀ i ∈ I,IsOpen (U i)) →
     (∀ S ⊆ I,S.Nonempty → (⋂ i ∈ S,U i).Nonempty → ContractibleSpace (⋂ i ∈ S,U i)) →
     let W:=(⋃ i ∈ I,U i:Set M)
     (∀ i,Module.Finite k (SingH k i W)) ∧
     (∀ i,I.card ≤ i → Subsingleton (SingH k i W)) ∧
     (∀ N,I.card < N → _cm k N W=_bl I U)
 | I,U,hopen,hcontr=>by
   induction I using Finset.induction_on generalizing U with
   | empty =>
     have hWe:(⋃ i ∈ (∅ : Finset ι),U i:Set M) = ∅ := by simp
     refine ⟨fun i=>by rw [hWe];haveI:=_E k i (∅ : Set M);infer_instance,
             fun i _=>by rw [hWe];exact _E k i (∅ : Set M),
             fun N _=>by
               rw [hWe];dsimp [_cm,_bl]
               have h1:∀ i,Module.finrank k (SingH k i (∅ : Set M))=0:=fun i=>by
                 haveI:=_E k i (∅ : Set M);exact Module.finrank_zero_of_subsingleton
               simp [h1]⟩
   | @insert j I hj ih =>
     have hopen':∀ i ∈ I,IsOpen (U i):=fun i hi=>hopen i (Finset.mem_insert_of_mem hi)
     have hcontr':∀ S ⊆ I,S.Nonempty → (⋂ i ∈ S,U i).Nonempty → ContractibleSpace (⋂ i ∈ S,U i) :=
       fun S hS hSne hne=>hcontr S (le_trans hS (Finset.subset_insert _ _)) hSne hne
     have hopenI:∀ i ∈ I,IsOpen (U j ∩ U i):=fun i hi =>
       (hopen j (Finset.mem_insert_self _ _)).inter (hopen' i hi)
     have hcontrI:∀ S ⊆ I,S.Nonempty → (⋂ i ∈ S,U j ∩ U i).Nonempty →
         ContractibleSpace (⋂ i ∈ S,U j ∩ U i):=fun S hS hSne hne=>by
       have heq:(⋂ i ∈ S,U j ∩ U i)=(⋂ i ∈ insert j S,U i):=by
         ext x;simp only [Set.mem_iInter,Set.mem_inter_iff,Finset.mem_insert]
         constructor
         · intro h i hi;rcases hi with rfl | hi
           · rcases hSne with ⟨i0,hi0⟩;exact (h i0 hi0).1
           · exact (h i hi).2
         · intro h i hi;exact ⟨h j (Or.inl rfl),h i (Or.inr hi)⟩
       haveI:=hcontr (insert j S) (Finset.insert_subset_insert j hS)
         (Finset.insert_nonempty _ _) (heq ▸ hne)
       let e:(⋂ i ∈ S,U j ∩ U i:Set M) ≃ₜ (⋂ i ∈ insert j S,U i:Set M) :=
         { toFun := fun x => ⟨x.1, heq ▸ x.2⟩
           invFun:=fun x=>⟨x.1,heq.symm ▸ x.2⟩
           left_inv:=fun _=>rfl,right_inv:=fun _=>rfl
           continuous_toFun:=continuous_subtype_val.subtype_mk (fun x=>heq ▸ x.2)
           continuous_invFun:=continuous_subtype_val.subtype_mk (fun x=>heq.symm ▸ x.2) }
       exact e.contractibleSpace_iff.mpr inferInstance
     have hIH':=ih U hopen' hcontr'
     have hIHI:=ih (fun i=>U j ∩ U i) hopenI hcontrI
     let W:Set M := ⋃ i ∈ insert j I,U i
     let W':Set M := ⋃ i ∈ I,U i
     let WI:Set M := ⋃ i ∈ I,U j ∩ U i
     have hW_eq:W=U j ∪ W':=by ext x;simp [W,W']
     have hWI_eq:WI=U j ∩ W':=by ext x;simp [WI,W']
     have hUj_contr:(U j).Nonempty → ContractibleSpace (U j):=fun hne=>by
       haveI := hcontr {j} (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
         (Finset.singleton_nonempty j) (by simpa using hne)
       let e : (⋂ i ∈ ({j} : Finset ι), U i : Set M) ≃ₜ U j :=
         { toFun := fun x => ⟨x.1, by simpa using x.2⟩
           invFun:=fun x=>⟨x.1,by simpa using x.2⟩
           left_inv:=fun _=>rfl,right_inv:=fun _=>rfl
           continuous_toFun:=continuous_subtype_val.subtype_mk (fun x=>by simpa using x.2)
           continuous_invFun:=continuous_subtype_val.subtype_mk (fun x=>by simpa using x.2) }
       exact e.contractibleSpace_iff.mp inferInstance
     have hU_fin:∀ i,Module.Finite k (SingH k i (U j)):=fun i=>by
       by_cases hne:(U j).Nonempty
       · haveI:=hUj_contr hne
         cases i with
         | zero=>exact Module.Finite.equiv (_b6 k (U j)).symm
         | succ r=>haveI:=_b k (r+1) (U j) (by omega);infer_instance
       · rw [Set.not_nonempty_iff_eq_empty.mp hne]
         haveI:=_E k i (∅ : Set M);infer_instance
     have hU_van:∀ i,1 ≤ i → Subsingleton (SingH k i (U j)):=fun i hi=>by
       by_cases hne:(U j).Nonempty
       · haveI:=hUj_contr hne;exact _b k i (U j) (by omega)
       · rw [Set.not_nonempty_iff_eq_empty.mp hne];exact _E k i (∅ : Set M)
     let UW : Set W := {x | (x : M) ∈ U j}
     let WW : Set W := {x | (x : M) ∈ W'}
     have hUW_o:IsOpen UW:=(hopen j (Finset.mem_insert_self _ _)).preimage continuous_subtype_val
     have hWW_o:IsOpen WW:=(isOpen_biUnion fun i hi=>hopen' i hi).preimage continuous_subtype_val
     have hcovW:UW ∪ WW=Set.univ:=by
       ext x;constructor;· intro _;trivial
       · intro _;change x.1 ∈ U j ∪ W';rw [← hW_eq];exact x.2
     have hq:=_ak k UW WW hUW_o hWW_o hcovW
     let S:=_cR k UW WW
     have hU_sub:U j ⊆ W:=by rw [hW_eq];exact Set.subset_union_left
     have hW'_sub:W' ⊆ W:=by rw [hW_eq];exact Set.subset_union_right
     have hWI_sub:WI ⊆ W:=by rw [hWI_eq];exact le_trans Set.inter_subset_left hU_sub
     have hhomeo : ∀ (T : Set M) (hT : T ⊆ W), ({x : W | (x : M) ∈ T} : Set W) ≃ₜ T := fun T hT =>
       { toFun := fun x => ⟨x.1.1, x.2⟩
         invFun:=fun x=>⟨⟨x.1,hT x.2⟩,x.2⟩
         left_inv:=fun _=>rfl,right_inv:=fun _=>rfl
         continuous_toFun:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
         continuous_invFun:=(continuous_subtype_val.subtype_mk _).subtype_mk _ }
     have hA_eq:∀ i,Nonempty ((_bI k (UW ∩ WW)).toCpx.H i ≃ₗ[k] SingH k i WI):=fun i=>by
       let eh:(UW ∩ WW:Set W) ≃ₜ WI :=
         { toFun := fun x => ⟨x.1.1, by rw [hWI_eq]; exact x.2⟩
           invFun := fun x => ⟨⟨x.1, hWI_sub x.2⟩, by change x.1 ∈ U j ∧ x.1 ∈ W'; exact (show x.1 ∈ U j ∩ W' by rw [← hWI_eq]; exact x.2)⟩
           left_inv:=fun _=>rfl,right_inv:=fun _=>rfl
           continuous_toFun:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk (fun x=>by rw [hWI_eq];exact x.2)
           continuous_invFun:=(continuous_subtype_val.subtype_mk (fun x=>hWI_sub x.2)).subtype_mk (fun x=>(show x.1 ∈ U j ∩ W' by rw [← hWI_eq];exact x.2)) }
       exact ⟨(_bH k (UW ∩ WW) i).trans (SingH.ofHomotopyEquiv k i eh.toHomotopyEquiv)⟩
     have hB_eq:∀ i,Nonempty ((_cB k UW WW).H i ≃ₗ[k] (SingH k i (U j) × SingH k i W')):=fun i=>by
       let pFst:Cpx.Hom (_cB k UW WW) (_bI k UW).toCpx :=
         { f := fun p => LinearMap.fst k ((_bI k UW).toCpx.obj p) ((_bI k WW).toCpx.obj p), comm := fun _ _ => rfl }
       let pSnd:Cpx.Hom (_cB k UW WW) (_bI k WW).toCpx :=
         { f := fun p => LinearMap.snd k ((_bI k UW).toCpx.obj p) ((_bI k WW).toCpx.obj p), comm := fun _ _ => rfl }
       let ePair:(_cB k UW WW).H i ≃ₗ[k]
           ((_bI k UW).toCpx.H i × (_bI k WW).toCpx.H i) :=
         LinearEquiv.ofBijective ((pFst.mapH i).prod (pSnd.mapH i))
           ⟨fun x y h=>by
             induction x using Cpx.H_ind with | h a ha =>
             induction y using Cpx.H_ind with | h b hb =>
             have h1:=(Cpx.mkH_eq_mkH_iff (_bI k UW).toCpx i a.1 b.1
               (by cases i <;> [exact trivial;exact congrArg Prod.fst ha])
               (by cases i <;> [exact trivial;exact congrArg Prod.fst hb])).mp (congrArg Prod.fst h)
             have h2:=(Cpx.mkH_eq_mkH_iff (_bI k WW).toCpx i a.2 b.2
               (by cases i <;> [exact trivial;exact congrArg Prod.snd ha])
               (by cases i <;> [exact trivial;exact congrArg Prod.snd hb])).mp (congrArg Prod.snd h)
             rw [Cpx.mkH_eq_mkH_iff];rcases h1 with ⟨wa,hwa⟩;rcases h2 with ⟨wb,hwb⟩
             exact ⟨(wa,wb),Prod.ext hwa hwb⟩,
            fun ⟨x,y⟩=>by
             induction x using Cpx.H_ind with | h a ha =>
             induction y using Cpx.H_ind with | h b hb =>
             exact ⟨(_cB k UW WW).mkH i (a,b) (by cases i <;> [exact trivial;exact Prod.ext ha hb]),
               Prod.ext (Cpx.Hom.mapH_mkH pFst i _ _) (Cpx.Hom.mapH_mkH pSnd i _ _)⟩⟩
       exact ⟨ePair.trans
         (((_bH k UW i).trans (SingH.ofHomotopyEquiv k i (hhomeo (U j) hU_sub).toHomotopyEquiv)).prodCongr
          ((_bH k WW i).trans (SingH.ofHomotopyEquiv k i (hhomeo W' hW'_sub).toHomotopyEquiv)))⟩
     have hC_eq:∀ i,(_bQ k (fun b:Bool=>if b then UW else WW)).toCpx.H i ≃ₗ[k]
         SingH k i W:=fun i=>LinearEquiv.ofBijective _ (hq i)
     refine ⟨?_,?_,?_⟩
     · intro i
       haveI:=hU_fin i;haveI:=hIH'.1 i
       haveI:Module.Finite k ((_cB k UW WW).H i):=Module.Finite.equiv (hB_eq i).some.symm
       cases i with
       | zero =>
         haveI:Module.Finite k ((_bQ k (fun b:Bool=>if b then UW else WW)).toCpx.H 0) :=
           Module.Finite.of_surjective (S.p.mapH 0) S.p_mapH_zero_surj
         exact Module.Finite.equiv (hC_eq 0)
       | succ r =>
         haveI:=hIHI.1 r
         haveI:Module.Finite k ((_bI k (UW ∩ WW)).toCpx.H r):=Module.Finite.equiv (hA_eq r).some.symm
         haveI:=Cpx.finite_of_exact (S.p.mapH (r+1)) (S.delta r) (S.exact_C r)
         exact Module.Finite.equiv (hC_eq (r+1))
     · intro i hi
       have hcard_ins:(insert j I).card=I.card+1:=Finset.card_insert_of_notMem hj
       haveI:=hU_van i (by omega)
       haveI:=hIH'.2.1 i (by omega)
       haveI:Subsingleton ((_cB k UW WW).H i):=(hB_eq i).some.toEquiv.subsingleton_congr.mpr inferInstance
       cases i with
       | zero=>omega
       | succ r =>
         haveI:=hIHI.2.1 r (by omega)
         haveI:Subsingleton ((_bI k (UW ∩ WW)).toCpx.H r) :=
           (hA_eq r).some.toEquiv.subsingleton_congr.mpr inferInstance
         exact (hC_eq (r+1)).symm.toEquiv.subsingleton_congr.mpr
           (Cpx.subsingleton_of_exact (S.p.mapH (r+1)) (S.delta r) (S.exact_C r))
     · intro N hN
       have hcard_ins:(insert j I).card=I.card+1:=Finset.card_insert_of_notMem hj
       haveI:∀ i,Module.Finite k ((_bI k (UW ∩ WW)).toCpx.H i):=fun i=>by
         haveI:=hIHI.1 i;exact Module.Finite.equiv (hA_eq i).some.symm
       haveI:∀ i,Module.Finite k ((_cB k UW WW).H i):=fun i=>by
         haveI:=hU_fin i;haveI:=hIH'.1 i;exact Module.Finite.equiv (hB_eq i).some.symm
       haveI:∀ i,Module.Finite k ((_bQ k (fun b:Bool=>if b then UW else WW)).toCpx.H i):=fun i=>by
         haveI:=hU_fin i;haveI:=hIH'.1 i
         cases i with
         | zero=>exact Module.Finite.of_surjective (S.p.mapH 0) S.p_mapH_zero_surj
         | succ r=>exact Cpx.finite_of_exact (S.p.mapH (r+1)) (S.delta r) (S.exact_C r)
       haveI:Subsingleton ((_bI k (UW ∩ WW)).toCpx.H (N - 1)):=by
         haveI:=hIHI.2.1 (N - 1) (by omega)
         exact (hA_eq (N - 1)).some.toEquiv.subsingleton_congr.mpr inferInstance
       have hadd:=S.euler_add (N - 1)
       rw [show (N - 1)+1=N by omega] at hadd
       have hsum_A:∑ i ∈ Finset.range N,(-1 : ℤ) ^ i * (Module.finrank k ((_bI k (UW ∩ WW)).toCpx.H i) : ℤ) =
           _cm k N WI :=
         Finset.sum_congr rfl fun i _=>by rw [LinearEquiv.finrank_eq (hA_eq i).some]
       have hsum_B:∑ i ∈ Finset.range N,(-1 : ℤ) ^ i * (Module.finrank k ((_cB k UW WW).H i) : ℤ) =
           _cm k N (U j)+_cm k N W':=by
         dsimp [_cm];rw [← Finset.sum_add_distrib]
         refine Finset.sum_congr rfl fun i _ => ?_
         haveI:=hU_fin i;haveI:=hIH'.1 i
         rw [LinearEquiv.finrank_eq (hB_eq i).some,Module.finrank_prod];push_cast;ring
       have hsum_C:∑ i ∈ Finset.range N,(-1 : ℤ) ^ i * (Module.finrank k ((_bQ k (fun b:Bool=>if b then UW else WW)).toCpx.H i) : ℤ) =
           _cm k N W :=
         Finset.sum_congr rfl fun i _=>by rw [LinearEquiv.finrank_eq (hC_eq i)]
       rw [hsum_A,hsum_B,hsum_C] at hadd
       classical
       have hchi_U:_cm k N (U j)=if (U j).Nonempty then 1 else 0:=by
         dsimp [_cm];rw [Finset.sum_eq_single 0]
         · split_ifs with hne
           · haveI:=hUj_contr hne;rw [LinearEquiv.finrank_eq (_b6 k (U j)),Module.finrank_self];simp
           · rw [Set.not_nonempty_iff_eq_empty.mp hne]
             haveI:=_E k 0 (∅ : Set M);simp [Module.finrank_zero_of_subsingleton]
         · intro i _ hi;haveI:=hU_van i (by omega);simp [Module.finrank_zero_of_subsingleton]
         · intro h;exact absurd (Finset.mem_range.mpr (by omega)) h
       rw [_1 j I hj U,← hIH'.2.2 N (by omega),← hIHI.2.2 N (by omega)]
       change _cm k N W=_
       have hW_add:=hadd inferInstance inferInstance
         (fun i hi=>by haveI:=hIHI.2.1 i (by omega);exact (hA_eq i).some.toEquiv.subsingleton_congr.mpr inferInstance)
         (fun i hi=>by
           cases i with
           | zero=>omega
           | succ r =>
             haveI:=hU_van (r+1) (by omega)
             haveI:=hIH'.2.1 (r+1) (by omega)
             haveI:=hIHI.2.1 r (by omega)
             haveI:Subsingleton ((_cB k UW WW).H (r+1)):=(hB_eq (r+1)).some.toEquiv.subsingleton_congr.mpr inferInstance
             haveI:Subsingleton ((_bI k (UW ∩ WW)).toCpx.H r):=(hA_eq r).some.toEquiv.subsingleton_congr.mpr inferInstance
             exact Cpx.subsingleton_of_exact (S.p.mapH (r+1)) (S.delta r) (S.exact_C r))
       rw [show _cm k N W=_cm k N (U j)+_cm k N W' - _cm k N WI by linarith [hW_add],hchi_U]
private lemma _2 {k V₁ V₂ W₁ W₂ : Type} [Field k]
   [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
   [AddCommGroup W₁] [Module k W₁] [AddCommGroup W₂] [Module k W₂]
   {f₁ : V₁ →ₗ[k] W₁} (hf₁ : Function.Bijective f₁)
   {f₂ : V₂ →ₗ[k] W₂} (hf₂ : Function.Bijective f₂)
   (iV:V₂ →ₗ[k] V₁) (iW:W₂ →ₗ[k] W₁)
   (hcomm:∀ v,iW (f₂ v)=f₁ (iV v)) (w:W₂) :
   (LinearEquiv.ofBijective f₁ hf₁).symm (iW w) =
     iV ((LinearEquiv.ofBijective f₂ hf₂).symm w):=by
 apply (LinearEquiv.ofBijective f₁ hf₁).injective
 rw [LinearEquiv.apply_symm_apply]
 change iW w=f₁ (iV ((LinearEquiv.ofBijective f₂ hf₂).symm w))
 rw [← hcomm]
 exact congrArg iW ((LinearEquiv.ofBijective f₂ hf₂).apply_symm_apply w).symm
private lemma _aK (k:Type) [Field k] (i : ℕ)
   {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
   {A₁ A₂ : Set X} {B₁ B₂ : Set Y} (hA : A₂ ⊆ A₁) (hB : B₂ ⊆ B₁)
   (hf1:∀ x ∈ A₁,f x ∈ B₁) (hf2:∀ x ∈ A₂,f x ∈ B₂) (w:RelH k i X A₂) :
   _cp k hB i (RelH.map k i f hf2 w)=RelH.map k i f hf1 (_cp k hA i w):=by
 have hcomm:(Cpx.Hom.comp
     (show Cpx.Hom (RelCpx k Y B₂) (RelCpx k Y B₁) from
       { f := fun _ => Submodule.mapQ _ _ LinearMap.id (fun _ hc σ hσ => (hc σ hσ).trans hB)
         comm:=fun _ y=>Quotient.inductionOn' y fun _=>rfl })
     (RelCpx.map k f hf2)) =
   Cpx.Hom.comp
     (RelCpx.map k f hf1)
     (show Cpx.Hom (RelCpx k X A₂) (RelCpx k X A₁) from
       { f := fun _ => Submodule.mapQ _ _ LinearMap.id (fun _ hc σ hσ => (hc σ hσ).trans hA)
         comm:=fun _ y=>Quotient.inductionOn' y fun _=>rfl }):=by
   apply Cpx.Hom.ext;funext p;apply LinearMap.ext;intro y;refine Quotient.inductionOn' y fun _=>rfl
 have:=_lCF (congrArg (fun g=>Cpx.Hom.mapH g i) hcomm) w
 rw [Cpx.Hom.mapH_comp,Cpx.Hom.mapH_comp,LinearMap.comp_apply,LinearMap.comp_apply] at this
 exact this
private lemma GoodCover.exciseChart_exists {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
   [ChartedSpace (_cE n) M] (G:GoodCover n M) (k:Type) [Field k]
   (j:Fin G.m) (i : ℕ) :
   ∃ (E:∀ (K:Set M),IsCompact K → K ⊆ G.U j →
       RelH k i (_cE n) (chartAt (_cE n) (G.base j) '' K)ᶜ ≃ₗ[k] RelH k i M Kᶜ),
     ∀ {K₁ K₂ : Set M} (hK₁c : IsCompact K₁) (hK₂c : IsCompact K₂)
       (hK₁U:K₁ ⊆ G.U j) (hK₂U:K₂ ⊆ G.U j) (hsub:K₁ ⊆ K₂)
       (α : RelH k i (_cE n) (chartAt (_cE n) (G.base j) '' K₂)ᶜ),
       _cp k (_sCM hsub) i (E K₂ hK₂c hK₂U α) =
       E K₁ hK₁c hK₁U
         (_cp k (_sCM (Set.image_mono hsub)) i α):=by
 let φ := chartAt (_cE n) (G.base j)
 let U:=G.U j
 let W := φ '' U
 have hW_open:IsOpen W :=
   φ.isOpen_image_of_subset_source (G.isOpen_U j) (G.U_subset_source j)
 let eH:U ≃ₜ W :=
   { toFun := fun x => ⟨φ x.1, ⟨x.1, x.2, rfl⟩⟩
     invFun:=fun y=>⟨φ.symm y.1,by rcases y.2 with ⟨x,hx,hxy⟩;rw [← hxy,φ.left_inv (G.U_subset_source j hx)];exact hx⟩
     left_inv:=fun x=>Subtype.ext (φ.left_inv (G.U_subset_source j x.2))
     right_inv:=fun y=>Subtype.ext (by
       rcases y.2 with ⟨x,hx,hxy⟩
       change φ (φ.symm y.1)=y.1
       rw [← hxy];exact φ.right_inv (φ.map_source (G.U_subset_source j hx)))
     continuous_toFun:=(φ.continuousOn.comp_continuous continuous_subtype_val (fun x=>G.U_subset_source j x.2)).subtype_mk _
     continuous_invFun:=(φ.symm.continuousOn.comp_continuous continuous_subtype_val (fun y=>by
       rcases y.2 with ⟨x,hx,hxy⟩;rw [← hxy];exact φ.map_source (G.U_subset_source j hx))).subtype_mk
       (fun y=>by rcases y.2 with ⟨x,hx,hxy⟩;change φ.symm y.1 ∈ U;rw [← hxy,φ.left_inv (G.U_subset_source j hx)];exact hx) }
 let eInv:C(↥W,↥U):=⟨eH.symm,eH.symm.continuous⟩
 have hcov1:∀ K,IsCompact K → K ⊆ U → ∀ x:M,x ∈ interior Kᶜ ∨ x ∈ interior U:=fun K hKc hKU x=>by
   by_cases hx:x ∈ U
   · exact Or.inr (by rw [interior_eq_iff_isOpen.mpr (G.isOpen_U j)];exact hx)
   · exact Or.inl (by rw [interior_eq_iff_isOpen.mpr hKc.isClosed.isOpen_compl];exact fun hK=>hx (hKU hK))
 have hcov3:∀ K,IsCompact K → K ⊆ U → ∀ y:_cE n,y ∈ interior (φ '' K)ᶜ ∨ y ∈ interior W:=fun K hKc hKU y=>by
   by_cases hy:y ∈ W
   · exact Or.inr (by rw [interior_eq_iff_isOpen.mpr hW_open];exact hy)
   · exact Or.inl (by
       have hcomp:IsCompact (φ '' K) :=
         hKc.image_of_continuousOn (φ.continuousOn.mono (le_trans hKU (G.U_subset_source j)))
       rw [interior_eq_iff_isOpen.mpr hcomp.isClosed.isOpen_compl]
       rintro ⟨x,hxK,rfl⟩;exact hy ⟨x,hKU hxK,rfl⟩)
 let hinv_map:∀ K,∀ (y:W),y ∈ (_bR W) ⁻¹' (φ '' K)ᶜ → eInv y ∈ (_bR U) ⁻¹' Kᶜ :=
   fun K y hy hmem=>hy ⟨(eH.symm y).1,hmem,congrArg Subtype.val (eH.apply_symm_apply y)⟩
 let e1 (K:Set M) (hKc:IsCompact K) (hKU:K ⊆ U) :
     RelH k i U ((_bR U) ⁻¹' Kᶜ) ≃ₗ[k] RelH k i M Kᶜ :=
   LinearEquiv.ofBijective (RelH.map k i (_bR U) (fun _ h=>h))
     (_ai Kᶜ U (hcov1 K hKc hKU) i)
 let e3 (K:Set M) (hKc:IsCompact K) (hKU:K ⊆ U) :
     RelH k i W ((_bR W) ⁻¹' (φ '' K)ᶜ) ≃ₗ[k] RelH k i (_cE n) (φ '' K)ᶜ :=
   LinearEquiv.ofBijective (RelH.map k i (_bR W) (fun _ h=>h))
     (_ai (φ '' K)ᶜ W (hcov3 K hKc hKU) i)
 let e2 (K:Set M) (hKU:K ⊆ U) :
     RelH k i W ((_bR W) ⁻¹' (φ '' K)ᶜ) ≃ₗ[k] RelH k i U ((_bR U) ⁻¹' Kᶜ) :=
   let f2:=RelCpx.map k (⟨eH,eH.continuous⟩:C(U,W))
     (A:=(_bR U) ⁻¹' Kᶜ) (B:=(_bR W) ⁻¹' (φ '' K)ᶜ)
     (fun x hx hmem=>by
       rcases hmem with ⟨x',hx'K,hx'eq⟩
       have:x'=x.1 := φ.injOn (G.U_subset_source j (hKU hx'K)) (G.U_subset_source j x.2) hx'eq
       exact hx (by change x.1 ∈ K; rwa [← this]))
   let g2:=RelCpx.map k eInv
     (A:=(_bR W) ⁻¹' (φ '' K)ᶜ) (B:=(_bR U) ⁻¹' Kᶜ) (hinv_map K)
   LinearEquiv.ofLinearMap (g2.mapH i) (f2.mapH i)
     (by
       rw [← Cpx.Hom.mapH_comp]
       have:Cpx.Hom.comp g2 f2=Cpx.Hom.id _:=by
         apply Cpx.Hom.ext;funext p;apply LinearMap.ext;intro x;refine Quotient.inductionOn' x fun c => ?_
         change Submodule.Quotient.mk ((SingCpx.map k eInv).f p ((SingCpx.map k (⟨eH,eH.continuous⟩:C(U,W))).f p c))=_
         rw [← LinearMap.comp_apply,show ((SingCpx.map k eInv).f p).comp ((SingCpx.map k (⟨eH,eH.continuous⟩:C(U,W))).f p) =
           (SingCpx.map k (ContinuousMap.comp eInv ⟨eH,eH.continuous⟩)).f p from by rw [SingCpx.map_comp];rfl]
         have hid:ContinuousMap.comp eInv ⟨eH,eH.continuous⟩=ContinuousMap.id U :=
           ContinuousMap.ext fun x=>eH.symm_apply_apply x
         rw [hid,SingCpx.map_id];rfl
       rw [this,Cpx.Hom.mapH_id])
     (by
       rw [← Cpx.Hom.mapH_comp]
       have:Cpx.Hom.comp f2 g2=Cpx.Hom.id _:=by
         apply Cpx.Hom.ext;funext p;apply LinearMap.ext;intro x;refine Quotient.inductionOn' x fun c => ?_
         change Submodule.Quotient.mk ((SingCpx.map k (⟨eH,eH.continuous⟩:C(U,W))).f p ((SingCpx.map k eInv).f p c))=_
         rw [← LinearMap.comp_apply,show ((SingCpx.map k (⟨eH,eH.continuous⟩:C(U,W))).f p).comp ((SingCpx.map k eInv).f p) =
           (SingCpx.map k (ContinuousMap.comp (⟨eH,eH.continuous⟩:C(U,W)) eInv)).f p from by rw [SingCpx.map_comp];rfl]
         have hid:ContinuousMap.comp (⟨eH,eH.continuous⟩:C(U,W)) eInv=ContinuousMap.id W :=
           ContinuousMap.ext fun y=>eH.apply_symm_apply y
         rw [hid,SingCpx.map_id];rfl
       rw [this,Cpx.Hom.mapH_id])
 refine ⟨fun K hKc hKU=>(e3 K hKc hKU).symm.trans ((e2 K hKU).trans (e1 K hKc hKU)),?_⟩
 intro K₁ K₂ hK₁c hK₂c hK₁U hK₂U hsub α
 have hsubA:(K₂ᶜ : Set M) ⊆ K₁ᶜ := _sCM hsub
 have hsubB:(φ '' K₂)ᶜ ⊆ (φ '' K₁)ᶜ := _sCM (Set.image_mono hsub)
 have hn1:=_aK k i (_bR U) (Set.preimage_mono hsubA) hsubA
   (fun _ h=>h) (fun _ h=>h)
 have hn2:=_aK k i eInv (Set.preimage_mono hsubB) (Set.preimage_mono hsubA)
   (hinv_map K₁) (hinv_map K₂)
 have hn3:=_2
   (_ai (φ '' K₁)ᶜ W (hcov3 K₁ hK₁c hK₁U) i)
   (_ai (φ '' K₂)ᶜ W (hcov3 K₂ hK₂c hK₂U) i)
   (_cp k (Set.preimage_mono hsubB) i) (_cp k hsubB i)
   (_aK k i (_bR W) (Set.preimage_mono hsubB) hsubB (fun _ h=>h) (fun _ h=>h))
 exact (hn1 _).trans (congrArg (e1 K₁ hK₁c hK₁U)
   ((hn2 _).trans (congrArg (e2 K₁ hK₁U) (hn3 α).symm)))
noncomputable def GoodCover.exciseChart {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
   [ChartedSpace (_cE n) M] (G:GoodCover n M) (k:Type) [Field k]
   (j:Fin G.m) (K:Set M) (hKc:IsCompact K) (hKU:K ⊆ G.U j) (i : ℕ) :
   RelH k i (_cE n) (chartAt (_cE n) (G.base j) '' K)ᶜ ≃ₗ[k] RelH k i M Kᶜ :=
 (G.exciseChart_exists k j i).choose K hKc hKU
lemma GoodCover.exciseChart_natural {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
   [ChartedSpace (_cE n) M] (G:GoodCover n M) (k:Type) [Field k]
   (j : Fin G.m) {K₁ K₂ : Set M} (hK₁c : IsCompact K₁) (hK₂c : IsCompact K₂)
   (hK₁U:K₁ ⊆ G.U j) (hK₂U:K₂ ⊆ G.U j) (hsub:K₁ ⊆ K₂) (i : ℕ)
   (α : RelH k i (_cE n) (chartAt (_cE n) (G.base j) '' K₂)ᶜ) :
   _cp k (_sCM hsub) i (G.exciseChart k j K₂ hK₂c hK₂U i α) =
   G.exciseChart k j K₁ hK₁c hK₁U i
     (_cp k (_sCM (Set.image_mono hsub)) i α) :=
 (G.exciseChart_exists k j i).choose_spec hK₁c hK₂c hK₁U hK₂U hsub α
private lemma _bV {k : Type} [Field k] {C : Cpx k} {p : ℕ} (a : C.H p) :
   ∃ x hx,a=C.mkH p x hx:=by
 induction a using Cpx.H_ind with | h x hx=>exact ⟨x,hx,rfl⟩
private lemma _B {d : ℕ} {M : Type} {f : M → _cE (d + 1)}
   {K : Set M} {L : List (Set (_cE (d + 1)))}
   (hL_prop:∀ C ∈ L,IsCompact C ∧ Convex ℝ C)
   (hL_eq:(⋃ C ∈ L,C)=f '' K)
   (α : RelH F2 (d+1) (_cE (d+1)) (f '' K)ᶜ)
   (hpt:∀ (x:M) (hx:x ∈ K),
     _cp F2 (_sCM (Set.image_mono (_sSM hx))) (d+1) α = 0) :
   α = 0:=by
 have hEq : ∀ {s t : Set (_cE (d + 1))} (hst : s = t)
     (β : RelH F2 (d+1) (_cE (d+1)) tᶜ),
     (∀ y (hy:y ∈ s),_cp F2 (_sCM (_sSM (hst ▸ hy))) (d+1) β = 0) →
     (∀ (γ : RelH F2 (d+1) (_cE (d+1)) sᶜ),(∀ y (hy:y ∈ s),_cp F2 (_sCM (_sSM hy)) (d+1) γ = 0) → γ = 0) →
     β = 0:=by
   rintro s _ rfl β hβ hinj;exact hinj β hβ
 have heq_img : ∀ {s t : Set (_cE (d + 1))} (hst : s = t)
     {hs : s ⊆ f '' K} {ht : t ⊆ f '' K},
     _cp F2 (_sCM hs) (d+1) α = 0 →
     _cp F2 (_sCM ht) (d+1) α = 0:=by
   rintro s _ rfl _ _ h;exact h
 exact hEq hL_eq α (fun y hy=>by
   have hy':y ∈ f '' K:=hL_eq ▸ hy
   rcases hy' with ⟨x,hx,rfl⟩
   exact heq_img Set.image_singleton
     (hs:=Set.image_mono (_sSM hx))
     (ht:=_sSM ⟨x,hx,rfl⟩) (hpt x hx)) (_s F2 d L hL_prop).2
private lemma _ay {d : ℕ} {M : Type} [TopologicalSpace M]
   [T2Space M] [ChartedSpace (_cE (d+1)) M] (G:GoodCover (d+1) M) (j:Fin G.m)
   {K₁ K₂ : Set M} (hK₁U : K₁ ⊆ G.U j) (hInt_comp : IsCompact (K₁ ∩ K₂))
   {L : List (Set (_cE (d + 1)))}
   (hL_prop:∀ C ∈ L,IsCompact C ∧ Convex ℝ C)
   (hL_eq:(⋃ C ∈ L,C)=chartAt (_cE (d+1)) (G.base j) '' (K₁ ∩ K₂))
   (hF2_uniq : ∀ (x : M) (a b : RelH F2 (d + 1) M {x}ᶜ), a ≠ 0 → b ≠ 0 → a = b)
   (μ₁ : RelH F2 (d+1) M K₁ᶜ) (μ₂ : RelH F2 (d+1) M K₂ᶜ)
   (hμ₁ : ∀ x (hx:x ∈ K₁),_cp F2 (_sCM (_sSM hx)) (d+1) μ₁ ≠ 0)
   (hμ₂ : ∀ x (hx:x ∈ K₂),_cp F2 (_sCM (_sSM hx)) (d+1) μ₂ ≠ 0) :
   _cp F2 (_sCM _iSL) (d+1) μ₁ -
   _cp F2 (_sCM _iSR) (d+1) μ₂ = 0:=by
 have hInt_sub:K₁ ∩ K₂ ⊆ G.U j:=le_trans _iSL hK₁U
 let eI:=G.exciseChart F2 j (K₁ ∩ K₂) hInt_comp hInt_sub (d+1)
 have hδ0:eI.symm (_cp F2 (_sCM _iSL) (d+1) μ₁ -
     _cp F2 (_sCM _iSR) (d+1) μ₂)=0:=by
   refine _B hL_prop hL_eq _ fun x ⟨hx₁,hx₂⟩ => ?_
   have hsub_x : ({x} : Set M) ⊆ K₁ ∩ K₂ := _sSM ⟨hx₁, hx₂⟩
   have hUx : ({x} : Set M) ⊆ G.U j := _sSM (hK₁U hx₁)
   have hnat:=G.exciseChart_natural F2 j isCompact_singleton hInt_comp hUx hInt_sub hsub_x (d+1)
     (eI.symm (_cp F2 (_sCM _iSL) (d+1) μ₁ -
       _cp F2 (_sCM _iSR) (d+1) μ₂))
   have hap:=eI.apply_symm_apply
     (_cp F2 (_sCM _iSL) (d+1) μ₁ -
       _cp F2 (_sCM _iSR) (d+1) μ₂)
   have h1:=_lCF (_bp F2
     (_sCM _iSL)
     (_sCM hsub_x) (d+1)) μ₁
   have h2:=_lCF (_bp F2
     (_sCM _iSR)
     (_sCM hsub_x) (d+1)) μ₂
   have hsub0:_cp F2 (_sCM hsub_x) (d+1)
       (_cp F2 (_sCM _iSL) (d+1) μ₁ -
         _cp F2 (_sCM _iSR) (d+1) μ₂)=0 :=
     (map_sub _ _ _).trans ((congrArg₂ (· - ·) h1 h2).trans (sub_eq_zero.mpr (hF2_uniq x _ _ (hμ₁ x hx₁) (hμ₂ x hx₂))))
   exact (G.exciseChart F2 j {x} isCompact_singleton hUx (d + 1)).injective
     (hnat.symm.trans ((congrArg (_cp F2 (_sCM hsub_x) (d+1)) hap).trans
       (hsub0.trans (map_zero _).symm)))
 exact eI.symm.injective (hδ0.trans (map_zero _).symm)
set_option maxHeartbeats 400000 in
theorem _a {n : ℕ} {M : Type} [TopologicalSpace M]
   [T2Space M] [CompactSpace M] [ChartedSpace (_cE n) M]
   (G:GoodCover n M) (hn:0 < n) :
   (∀ (k:Type) [Field k] (i : ℕ),n < i → Subsingleton (SingH k i M)) ∧
   ∃ μ : SingH F2 n M,
     ∀ x:M,
       _cp F2 (Set.empty_subset ({x}ᶜ : Set M)) n
         ((show Cpx.Hom (SingCpx F2 M) (RelCpx F2 M ∅) from
           { f := fun _ => (_ch F2 ∅ _).mkQ
             comm:=fun _ _=>rfl }).mapH n μ) ≠ 0:=by
 rcases Nat.exists_eq_succ_of_ne_zero (by omega:n ≠ 0) with ⟨d,rfl⟩
 have hBall_comp:∀ j:Fin G.m,IsCompact (G.K j):=G.isCompact_K
 have hBall_conv:∀ j:Fin G.m,Convex ℝ (chartAt (_cE (d+1)) (G.base j) '' G.K j):=fun j=>by
   have heq:chartAt (_cE (d+1)) (G.base j) '' G.K j =
       Metric.closedBall (G.center j) (G.innerRadius j):=by
     ext y;constructor
     · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
       rw [(chartAt (_cE (d+1)) (G.base j)).right_inv
         (G.ball_subset_target j (Metric.closedBall_subset_ball (G.innerRadius_lt j) hz))]
       exact hz
     · intro hy
       exact ⟨(chartAt (_cE (d+1)) (G.base j)).symm y,⟨y,hy,rfl⟩,
         (chartAt (_cE (d+1)) (G.base j)).right_inv
           (G.ball_subset_target j (Metric.closedBall_subset_ball (G.innerRadius_lt j) hy))⟩
   rw [heq];exact convex_closedBall _ _
 have hBall_ne:∀ j:Fin G.m,(G.K j).Nonempty:=fun j =>
   ⟨(chartAt (_cE (d+1)) (G.base j)).symm (G.center j),G.center j,
     Metric.mem_closedBall_self (G.innerRadius_pos j).le,rfl⟩
 have hloc_F2 : ∀ x : M, Nonempty (RelH F2 (d + 1) M {x}ᶜ ≃ₗ[F2] F2) := fun x => by
   obtain ⟨j,hj⟩:=G.cover_closed x
   have hxc : IsCompact ({x} : Set M) := isCompact_singleton
   have hxU : ({x} : Set M) ⊆ G.U j := _sSM (G.K_subset_U j hj)
   have e := (G.exciseChart F2 j {x} hxc hxU (d + 1)).symm
   rw [Set.image_singleton] at e
   have e2 := (_aS F2 d {chartAt (_cE (d + 1)) (G.base j) x}
     isCompact_singleton (convex_singleton _) ⟨_,rfl⟩).2
   exact ⟨e.trans e2.some⟩
 have hF2_uniq : ∀ (x : M) (a b : RelH F2 (d + 1) M {x}ᶜ), a ≠ 0 → b ≠ 0 → a = b := by
   intro x a b ha hb
   let e:=(hloc_F2 x).some
   apply e.injective
   have ha1:e a ≠ 0:=fun h=>ha (e.injective (h.trans e.map_zero.symm))
   have hb1:e b ≠ 0:=fun h=>hb (e.injective (h.trans e.map_zero.symm))
   have hZ2:∀ u:F2,u ≠ 0 → u=1:=by decide
   rw [hZ2 (e a) ha1,hZ2 (e b) hb1]
 have hInter_list_spec:∀ (j:Fin G.m) (S:Finset (Fin G.m)),
     let φ := chartAt (_cE (d+1)) (G.base j)
     let KS:Set M := ⋃ i ∈ S,G.K i
     let L:List (Set (_cE (d+1))):=S.toList.map fun i => φ '' (G.K j ∩ G.K i)
     (∀ C ∈ L,IsCompact C ∧ Convex ℝ C) ∧ (⋃ C ∈ L,C) = φ '' (G.K j ∩ KS):=by
   intro j S φ KS L
   refine ⟨?_,?_⟩
   · intro C hC
     rcases List.mem_map.mp hC with ⟨i,_,rfl⟩
     have hcomp_ji:IsCompact (G.K j ∩ G.K i):=(G.isCompact_K j).inter_right (G.isCompact_K i).isClosed
     have hsub_ji:G.K j ∩ G.K i ⊆ G.U j:=le_trans _iSL (G.K_subset_U j)
     refine ⟨hcomp_ji.image_of_continuousOn (φ.continuousOn.mono (le_trans hsub_ji (G.U_subset_source j))),?_⟩
     by_cases hne:(G.K j ∩ G.K i).Nonempty
     · have heq : φ '' (G.K j ∩ G.K i) =
           (φ '' (G.U j ∩ G.U i)) ∩
           Metric.closedBall (G.center j) (G.innerRadius j) ∩
           (G.aff_transition j i).choose ⁻¹' Metric.closedBall (G.center i) (G.innerRadius i):=by
         ext y;constructor
         · rintro ⟨x,⟨hxj,hxi⟩,rfl⟩
           have hxUj:=G.K_subset_U j hxj;have hxUi:=G.K_subset_U i hxi
           have ha:=(G.aff_transition j i).choose_spec x ⟨hxUj,hxUi⟩
           refine ⟨⟨⟨x,⟨hxUj,hxUi⟩,rfl⟩,?_⟩,?_⟩
           · rcases hxj with ⟨z,hz,hzx⟩
             rw [← hzx,φ.right_inv (G.ball_subset_target j (Metric.closedBall_subset_ball (G.innerRadius_lt j) hz))]
             exact hz
           · apply Set.mem_preimage.mpr
             rw [← ha];rcases hxi with ⟨z,hz,hzx⟩
             rw [← hzx,(chartAt (_cE (d+1)) (G.base i)).right_inv
               (G.ball_subset_target i (Metric.closedBall_subset_ball (G.innerRadius_lt i) hz))]
             exact hz
         · rintro ⟨⟨⟨x,⟨hxUj,hxUi⟩,rfl⟩,hyj⟩,hyi⟩
           refine ⟨x,⟨⟨φ x,hyj,φ.left_inv (G.U_subset_source j hxUj)⟩,?_⟩,rfl⟩
           have ha:=(G.aff_transition j i).choose_spec x ⟨hxUj,hxUi⟩
           exact ⟨chartAt (_cE (d+1)) (G.base i) x,by rw [ha];exact hyi,
             (chartAt (_cE (d+1)) (G.base i)).left_inv (G.U_subset_source i hxUi)⟩
       rw [heq]
       have hconv_U:Convex ℝ (φ '' (G.U j ∩ G.U i)):=by
         have hbi : (G.U j ∩ G.U i) = ⋂ l ∈ ({j, i} : Finset (Fin G.m)), G.U l := by ext x; simp
         rw [hbi]; exact (G.chart_image_inter_U_convex_open {j, i} j (by simp)).2.1
       exact (hconv_U.inter (convex_closedBall _ _)).inter
         ((convex_closedBall _ _).affine_preimage (G.aff_transition j i).choose.toAffineMap)
     · rw [Set.not_nonempty_iff_eq_empty.mp hne,Set.image_empty];exact convex_empty
   · ext y;simp only [L,KS,Set.mem_iUnion,Set.mem_image,Set.mem_inter_iff,List.mem_map,Finset.mem_toList]
     constructor
     · rintro ⟨_,⟨i,hi,rfl⟩,x,⟨hxj,hxi⟩,rfl⟩;exact ⟨x,⟨hxj,i,hi,hxi⟩,rfl⟩
     · rintro ⟨x,⟨hxj,i,hi,hxi⟩,rfl⟩;exact ⟨φ '' (G.K j ∩ G.K i),⟨i,hi,rfl⟩,x,⟨hxj,hxi⟩,rfl⟩
 have hInd:∀ (k:Type) [Field k] (S:Finset (Fin G.m)),
     let KS:Set M := ⋃ j ∈ S,G.K j
     (∀ i : ℕ,(d+1) < i → Subsingleton (RelH k i M KSᶜ)) ∧
     (∀ α : RelH k (d+1) M KSᶜ,
       (∀ x (hx:x ∈ KS),
         _cp k (_sCM (_sSM hx)) (d+1) α = 0) →
       α = 0):=by
   intro k _ S
   classical
   induction S using Finset.induction_on with
   | empty =>
     have hS:(⋃ j ∈ (∅ : Finset (Fin G.m)),G.K j)ᶜ = Set.univ:=by simp
     have hsub:∀ i,Subsingleton (RelH k i M Set.univ):=fun i=>by
       refine subsingleton_iff.mpr fun a b => ?_
       induction a using Cpx.H_ind with | h x _=>induction b using Cpx.H_ind with | h y _ =>
       have hx0:x=0:=Quotient.inductionOn' x fun _=>(Submodule.Quotient.mk_eq_zero _).mpr fun _ _=>Set.subset_univ _
       have hy0:y=0:=Quotient.inductionOn' y fun _=>(Submodule.Quotient.mk_eq_zero _).mpr fun _ _=>Set.subset_univ _
       rw [Cpx.mkH_eq_mkH_iff];exact ⟨0,by rw [map_zero,hx0,hy0,sub_self]⟩
     refine ⟨fun i _ => ?_,fun α _ => ?_⟩
     · have:=hsub i;rwa [hS]
     · have:Subsingleton (RelH k (d+1) M (⋃ j ∈ (∅ : Finset (Fin G.m)),G.K j)ᶜ):=by
         rw [hS];exact hsub (d+1)
       exact this.elim α 0
   | @insert j S hj ih =>
     let KS:Set M := ⋃ i ∈ S,G.K i
     let K_ins:Set M := ⋃ i ∈ insert j S,G.K i
     let φ := chartAt (_cE (d+1)) (G.base j)
     have hKins_eq:K_ins=G.K j ∪ KS:=by ext x;simp [K_ins,KS]
     have hKS_comp:IsCompact KS:=S.isCompact_biUnion fun i _=>G.isCompact_K i
     have hInt_comp:IsCompact (G.K j ∩ KS):=(G.isCompact_K j).inter_right hKS_comp.isClosed
     have hInt_sub:G.K j ∩ KS ⊆ G.U j:=le_trans _iSL (G.K_subset_U j)
     let L:List (Set (_cE (d+1))):=S.toList.map fun i => φ '' (G.K j ∩ G.K i)
     obtain ⟨hL_prop,hL_eq⟩:=hInter_list_spec j S
     have ⟨hInt_van,hInt_inj⟩:=_s k d L hL_prop
     have hIntM_van:∀ i,(d+1) < i → Subsingleton (RelH k i M (G.K j ∩ KS)ᶜ):=fun i hi=>by
       have e:=G.exciseChart k j (G.K j ∩ KS) hInt_comp hInt_sub i
       rw [← hL_eq] at e
       haveI:=hInt_van i (by omega)
       exact e.symm.toEquiv.subsingleton_congr.mpr inferInstance
     have hKj_van:∀ i,(d+1) < i → Subsingleton (RelH k i M (G.K j)ᶜ):=fun i hi=>by
       have e:=G.exciseChart k j (G.K j) (G.isCompact_K j) (G.K_subset_U j) i
       haveI:=(_aS k d (φ '' G.K j)
         ((G.isCompact_K j).image_of_continuousOn (φ.continuousOn.mono (le_trans (G.K_subset_U j) (G.U_subset_source j))))
         (hBall_conv j) ((hBall_ne j).image φ)).1 i (by omega)
       exact e.symm.toEquiv.subsingleton_congr.mpr inferInstance
     have hA_open:IsOpen (G.K j)ᶜ := (G.isCompact_K j).isClosed.isOpen_compl
     have hB_open:IsOpen KSᶜ := hKS_comp.isClosed.isOpen_compl
     have hAB_inter:(G.K j)ᶜ ∩ KSᶜ = K_insᶜ := by rw [hKins_eq,Set.compl_union]
     have hAB_union:(G.K j)ᶜ ∪ KSᶜ = (G.K j ∩ KS)ᶜ := by rw [Set.compl_inter]
     constructor
     · intro i hi
       haveI:=hKj_van i hi;haveI:=ih.1 i hi
       haveI:Subsingleton (RelH k (i+1) M ((G.K j)ᶜ ∪ KSᶜ)):=by
         rw [hAB_union];exact hIntM_van (i+1) (by omega)
       rw [← hAB_inter]
       exact _f (G.K j)ᶜ KSᶜ hA_open hB_open i
     · intro α hα
       have hαK:_cp k (_sCM (fun x hx=>by
           change x ∈ K_ins;rw [hKins_eq];exact Or.inl hx)) (d+1) α = 0:=by
         rcases hBall_ne j with ⟨x,hx⟩
         let e:=G.exciseChart k j (G.K j) (G.isCompact_K j) (G.K_subset_U j) (d+1)
         have hbij:=_t k d isCompact_singleton (convex_singleton (φ x))
           ⟨φ x,rfl⟩
           ((G.isCompact_K j).image_of_continuousOn (φ.continuousOn.mono (le_trans (G.K_subset_U j) (G.U_subset_source j))))
           (hBall_conv j) (_sSM ⟨x,hx,rfl⟩)
         set αK := _cp k (Set.compl_subset_compl.mpr (by change G.K j ⊆ K_ins; rw [hKins_eq]; exact Set.subset_union_left)) (d + 1) α
         apply e.symm.injective;rw [map_zero];apply hbij.1;rw [map_zero]
         have hnat:=G.exciseChart_natural k j isCompact_singleton (G.isCompact_K j)
           (_sSM (G.K_subset_U j hx)) (G.K_subset_U j)
           (_sSM hx) (d+1) (e.symm αK)
         rw [e.apply_symm_apply] at hnat
         have h1:_cp k (_sCM (_sSM hx)) (d+1) αK=0:=by
           have:=_lCF (_bp k
             (Set.compl_subset_compl.mpr (by change G.K j ⊆ K_ins; rw [hKins_eq]; exact Set.subset_union_left))
             (_sCM (_sSM hx)) (d+1)) α
           exact this.trans (hα x (by change x ∈ K_ins; rw [hKins_eq]; exact Or.inl hx))
         have hex:_cp k (_sCM (Set.image_mono (_sSM hx))) (d+1) (e.symm αK)=0:=by
           apply (G.exciseChart k j {x} isCompact_singleton (_sSM (G.K_subset_U j hx)) (d + 1)).injective
           rw [map_zero,← hnat,h1]
         have heq_img:∀ (s t:Set (_cE (d+1))) (hst:s=t) (hs:s ⊆ φ '' G.K j) (ht:t ⊆ φ '' G.K j),
             _cp k (_sCM hs) (d+1) (e.symm αK)=0 →
             _cp k (_sCM ht) (d+1) (e.symm αK)=0:=by
           rintro s _ rfl _ _ h;exact h
         exact heq_img (φ '' {x}) {φ x} Set.image_singleton
           (Set.image_mono (_sSM hx))
           (_sSM (⟨x,hx,rfl⟩ : φ x ∈ φ '' G.K j)) hex
       have hαS : _cp k (Set.compl_subset_compl.mpr (by change KS ⊆ K_ins; rw [hKins_eq]; exact Set.subset_union_right)) (d + 1) α = 0 :=
         ih.2 _ fun x hx=>by
           have:=_lCF (_bp k
             (Set.compl_subset_compl.mpr (by change KS ⊆ K_ins; rw [hKins_eq]; exact Set.subset_union_right))
             (_sCM (_sSM hx)) (d+1)) α
           exact this.trans (hα x (by change x ∈ K_ins; rw [hKins_eq]; exact Or.inr hx))
       let Srel:=_b1 k (G.K j)ᶜ KSᶜ
       haveI hInt_top:Subsingleton ((_aX k (G.K j)ᶜ KSᶜ).H ((d+1)+1)):=by
         have hq:=_D k (G.K j)ᶜ KSᶜ hA_open hB_open ((d+1)+1)
         haveI:Subsingleton (RelH k ((d+1)+1) M ((G.K j)ᶜ ∪ KSᶜ)):=by
           rw [hAB_union];exact hIntM_van ((d+1)+1) (by omega)
         exact (LinearEquiv.ofBijective _ hq).toEquiv.subsingleton_congr.mpr inferInstance
       let α':RelH k (d+1) M ((G.K j)ᶜ ∩ KSᶜ):=_cp k (by rw [hAB_inter]) (d+1) α
       have hker:Srel.i.mapH (d+1) α'=0:=by
         induction α using Cpx.H_ind with | h x hx =>
         have h1:=hαK;dsimp only [_cp] at h1;rw [Cpx.Hom.mapH_mkH] at h1
         have h2:=hαS;dsimp only [_cp] at h2;rw [Cpx.Hom.mapH_mkH] at h2
         rw [Cpx.mkH_eq_zero_iff] at h1 h2
         rcases h1 with ⟨w1,hw1⟩;rcases h2 with ⟨w2,hw2⟩
         dsimp only [α',_cp]
         rw [Cpx.Hom.mapH_mkH,Cpx.Hom.mapH_mkH,Cpx.mkH_eq_zero_iff]
         exact ⟨(w1,w2),Prod.ext
           (hw1.trans (Quotient.inductionOn' x fun _=>rfl))
           (hw2.trans (Quotient.inductionOn' x fun _=>rfl))⟩
       have hker' : α' ∈ LinearMap.range (Srel.delta (d+1)):=by rw [Srel.exact_A (d+1)];exact hker
       rcases hker' with ⟨c,hc⟩
       rw [Subsingleton.elim c 0,map_zero] at hc
       have hback:=LinearMap.congr_fun (_bp k (by rw [hAB_inter]:K_insᶜ ⊆ (G.K j)ᶜ ∩ KSᶜ)
         (by rw [hAB_inter]:(G.K j)ᶜ ∩ KSᶜ ⊆ K_insᶜ) (d+1)) α
       have hid:_cp k (le_rfl:K_insᶜ ⊆ K_insᶜ) (d+1)=LinearMap.id:=by
         apply LinearMap.ext;intro z;induction z using Cpx.H_ind with | h y hy =>
         change (RelCpx k M K_insᶜ).mkH (d+1)
           (Submodule.mapQ (_ch k K_insᶜ (d+1)) (_ch k K_insᶜ (d+1)) LinearMap.id le_rfl y) _ =
           (RelCpx k M K_insᶜ).mkH (d+1) y hy
         congr 1;refine Quotient.inductionOn' y fun c => ?_
         exact (Submodule.mapQ_apply (_ch k K_insᶜ (d+1)) (_ch k K_insᶜ (d+1)) LinearMap.id _).trans rfl
       rw [hid,LinearMap.id_apply] at hback
       rw [← hback];exact (congrArg _ hc.symm).trans (map_zero _)
 have hExist:∀ S:Finset (Fin G.m),
     let KS:Set M := ⋃ j ∈ S,G.K j
     ∃ μ : RelH F2 (d+1) M KSᶜ,
       ∀ x (hx:x ∈ KS),
         _cp F2 (_sCM (_sSM hx)) (d+1) μ ≠ 0:=by
   intro S
   classical
   induction S using Finset.induction_on with
   | empty=>exact ⟨0,fun x hx=>by simp at hx⟩
   | @insert j S hj ih =>
     rcases ih with ⟨μS,hμS⟩
     let e_j:=G.exciseChart F2 j (G.K j) (G.isCompact_K j) (G.K_subset_U j) (d+1)
     let φ := chartAt (_cE (d+1)) (G.base j)
     let e_j2:=(_aS F2 d (φ '' G.K j)
       ((G.isCompact_K j).image_of_continuousOn (φ.continuousOn.mono (le_trans (G.K_subset_U j) (G.U_subset_source j))))
       (hBall_conv j) ((hBall_ne j).image φ)).2.some
     let μj:RelH F2 (d+1) M (G.K j)ᶜ := e_j (e_j2.symm 1)
     have hμj:∀ x (hx:x ∈ G.K j),
         _cp F2 (_sCM (_sSM hx)) (d+1) μj ≠ 0:=by
       intro x hx
       have hnat:=G.exciseChart_natural F2 j isCompact_singleton (G.isCompact_K j)
         (_sSM (G.K_subset_U j hx)) (G.K_subset_U j)
         (_sSM hx) (d+1) (e_j2.symm 1)
       dsimp only [μj,e_j]
       rw [hnat]
       intro h0
       have h1 := (G.exciseChart F2 j {x} isCompact_singleton (_sSM (G.K_subset_U j hx)) (d + 1)).injective (h0.trans (map_zero _).symm)
       have hbij:=_t F2 d isCompact_singleton (convex_singleton (φ x))
         ⟨φ x,rfl⟩
         ((G.isCompact_K j).image_of_continuousOn (φ.continuousOn.mono (le_trans (G.K_subset_U j) (G.U_subset_source j))))
         (hBall_conv j) (_sSM ⟨x,hx,rfl⟩)
       have heq_img:∀ (s t:Set (_cE (d+1))) (hst:s=t) (hs:s ⊆ φ '' G.K j) (ht:t ⊆ φ '' G.K j),
           _cp F2 (_sCM hs) (d+1) (e_j2.symm 1)=0 →
           _cp F2 (_sCM ht) (d+1) (e_j2.symm 1)=0:=by
         rintro s _ rfl _ _ h;exact h
       have h1s := heq_img (φ '' {x}) {φ x} Set.image_singleton
         (Set.image_mono (_sSM hx))
         (_sSM (⟨x,hx,rfl⟩ : φ x ∈ φ '' G.K j)) h1
       have h2:=hbij.1 (h1s.trans (map_zero _).symm)
       have h3:=e_j2.symm.injective (h2.trans (map_zero _).symm)
       exact one_ne_zero h3
     let KS:Set M := ⋃ i ∈ S,G.K i
     let K_ins:Set M := ⋃ i ∈ insert j S,G.K i
     have hKins_eq:K_ins=G.K j ∪ KS:=by ext x;simp [K_ins,KS]
     have hKS_comp:IsCompact KS:=S.isCompact_biUnion fun i _=>G.isCompact_K i
     have hInt_comp:IsCompact (G.K j ∩ KS):=(G.isCompact_K j).inter_right hKS_comp.isClosed
     have hInt_sub:G.K j ∩ KS ⊆ G.U j:=le_trans _iSL (G.K_subset_U j)
     have hA_open:IsOpen (G.K j)ᶜ := (G.isCompact_K j).isClosed.isOpen_compl
     have hB_open:IsOpen KSᶜ := hKS_comp.isClosed.isOpen_compl
     have hAB_inter:(G.K j)ᶜ ∩ KSᶜ = K_insᶜ := by rw [hKins_eq,Set.compl_union]
     have hAB_union:(G.K j)ᶜ ∪ KSᶜ = (G.K j ∩ KS)ᶜ := by rw [Set.compl_inter]
     let L:List (Set (_cE (d+1))):=S.toList.map fun i => φ '' (G.K j ∩ G.K i)
     obtain ⟨hL_prop,hL_eq⟩:=hInter_list_spec j S
     have hdiff_zero :
         _cp F2 (_sCM _iSL) (d+1) μj -
         _cp F2 (_sCM _iSR) (d+1) μS=0 :=
       _ay G j (G.K_subset_U j) hInt_comp hL_prop hL_eq hF2_uniq μj μS hμj hμS
     let Srel:=_b1 F2 (G.K j)ᶜ KSᶜ
     rcases _bV μj with ⟨xj,hxj,hμj_eq⟩
     rcases _bV μS with ⟨xS,hxS,hμS_eq⟩
     let b:(_b0 F2 (G.K j)ᶜ KSᶜ).H (d+1) :=
       (_b0 F2 (G.K j)ᶜ KSᶜ).mkH (d+1) (xj,xS) (Prod.ext hxj hxS)
     have hb_ker:Srel.p.mapH (d+1) b=0:=by
       have hq:=_D F2 (G.K j)ᶜ KSᶜ hA_open hB_open (d+1)
       apply (LinearEquiv.ofBijective _ hq).injective
       rw [map_zero]
       have heq_p:(_aY F2 (G.K j)ᶜ KSᶜ).mapH (d+1) (Srel.p.mapH (d+1) b) =
           _cp F2 (by rw [hAB_union];exact Set.compl_subset_compl.mpr Set.inter_subset_left) (d+1)
             ((RelCpx F2 M (G.K j)ᶜ).mkH (d+1) xj hxj) -
           _cp F2 (by rw [hAB_union];exact Set.compl_subset_compl.mpr Set.inter_subset_right) (d+1)
             ((RelCpx F2 M KSᶜ).mkH (d+1) xS hxS):=by
         have hp_eq:Srel.p.mapH (d+1) b=(_aX F2 (G.K j)ᶜ KSᶜ).mkH (d+1) (Srel.p.f (d+1) (xj,xS)) (Srel.p.map_Z (d+1) (Prod.ext hxj hxS)) :=
           Cpx.Hom.mapH_mkH Srel.p (d+1) (xj,xS) (Prod.ext hxj hxS)
         rw [hp_eq,Cpx.Hom.mapH_mkH,_cp,_cp,Cpx.Hom.mapH_mkH,Cpx.Hom.mapH_mkH,← Cpx.mkH_sub]
         congr 1
         refine Quotient.inductionOn' xj fun cj=>Quotient.inductionOn' xS fun cS => ?_
         exact (sub_eq_add_neg
           (Submodule.Quotient.mk cj:(Sing (d+1) M →₀ F2) ⧸ _ch F2 ((G.K j)ᶜ ∪ KSᶜ) (d+1))
           (Submodule.Quotient.mk cS)).symm
       change (_aY F2 (G.K j)ᶜ KSᶜ).mapH (d+1) (Srel.p.mapH (d+1) b)=0
       rw [heq_p,← hμj_eq,← hμS_eq]
       have hmap:=congrArg (_cp F2 (by rw [hAB_union]:(G.K j ∩ KS)ᶜ ⊆ (G.K j)ᶜ ∪ KSᶜ) (d+1)) hdiff_zero
       rw [map_zero,map_sub] at hmap
       have hl1:=_lCF (_bp F2
         (_sCM _iSL)
         (by rw [hAB_union]:(G.K j ∩ KS)ᶜ ⊆ (G.K j)ᶜ ∪ KSᶜ) (d+1)) μj
       have hl2:=_lCF (_bp F2
         (_sCM _iSR)
         (by rw [hAB_union]:(G.K j ∩ KS)ᶜ ⊆ (G.K j)ᶜ ∪ KSᶜ) (d+1)) μS
       rw [LinearMap.comp_apply] at hl1 hl2
       exact (congrArg₂ (· - ·) hl1.symm hl2.symm).trans hmap
     have hb':b ∈ LinearMap.range (Srel.i.mapH (d+1)):=by rw [Srel.exact_B (d+1)];exact hb_ker
     rcases hb' with ⟨μ',hμ'⟩
     refine ⟨_cp F2 (by rw [hAB_inter]:(G.K j)ᶜ ∩ KSᶜ ⊆ K_insᶜ) (d+1) μ',fun x hx => ?_⟩
     have hx_u:x ∈ G.K j ∪ KS:=hKins_eq ▸ hx
     rcases hx_u with hxj' | hxS'
     · have hproj : _cp F2 (Set.compl_subset_compl.mpr (by change G.K j ⊆ K_ins; rw [hKins_eq]; exact Set.subset_union_left)) (d + 1)
           (_cp F2 (by rw [hAB_inter]:(G.K j)ᶜ ∩ KSᶜ ⊆ K_insᶜ) (d+1) μ') = μj:=by
         have hc:=_lCF (_bp F2
           (by rw [hAB_inter]:(G.K j)ᶜ ∩ KSᶜ ⊆ K_insᶜ)
           (Set.compl_subset_compl.mpr (by change G.K j ⊆ K_ins; rw [hKins_eq]; exact Set.subset_union_left)) (d + 1)) μ'
         rw [LinearMap.comp_apply] at hc;rw [hc,hμj_eq]
         rcases (show ∃ y hy,μ'=(RelCpx F2 M ((G.K j)ᶜ ∩ KSᶜ)).mkH (d+1) y hy from
           Quotient.inductionOn' μ' fun ⟨y,hy⟩=>⟨y,hy,rfl⟩) with ⟨y,hy,hμ'_eq⟩
         rw [hμ'_eq] at hμ' ⊢
         rw [Cpx.Hom.mapH_mkH] at hμ'
         have hpair:=(Cpx.mkH_eq_mkH_iff (_b0 F2 (G.K j)ᶜ KSᶜ) (d+1)
           (Srel.i.f (d+1) y) (xj,xS) (Srel.i.map_Z (d+1) hy) (Prod.ext hxj hxS)).mp hμ'
         rw [_cp,Cpx.Hom.mapH_mkH,Cpx.mkH_eq_mkH_iff]
         rcases hpair with ⟨w,hw⟩;exact ⟨w.1,congrArg Prod.fst hw⟩
       have hcomp:=_lCF (_bp F2
         (Set.compl_subset_compl.mpr (by change G.K j ⊆ K_ins; rw [hKins_eq]; exact Set.subset_union_left))
         (_sCM (_sSM hxj')) (d+1))
         (_cp F2 (by rw [hAB_inter]:(G.K j)ᶜ ∩ KSᶜ ⊆ K_insᶜ) (d+1) μ')
       rw [LinearMap.comp_apply] at hcomp
       rw [← hcomp,hproj];exact hμj x hxj'
     · have hproj : _cp F2 (Set.compl_subset_compl.mpr (by change KS ⊆ K_ins; rw [hKins_eq]; exact Set.subset_union_right)) (d + 1)
           (_cp F2 (by rw [hAB_inter]:(G.K j)ᶜ ∩ KSᶜ ⊆ K_insᶜ) (d+1) μ') = μS:=by
         have hc:=_lCF (_bp F2
           (by rw [hAB_inter]:(G.K j)ᶜ ∩ KSᶜ ⊆ K_insᶜ)
           (Set.compl_subset_compl.mpr (by change KS ⊆ K_ins; rw [hKins_eq]; exact Set.subset_union_right)) (d + 1)) μ'
         rw [LinearMap.comp_apply] at hc;rw [hc,hμS_eq]
         rcases (show ∃ y hy,μ'=(RelCpx F2 M ((G.K j)ᶜ ∩ KSᶜ)).mkH (d+1) y hy from
           Quotient.inductionOn' μ' fun ⟨y,hy⟩=>⟨y,hy,rfl⟩) with ⟨y,hy,hμ'_eq⟩
         rw [hμ'_eq] at hμ' ⊢
         rw [Cpx.Hom.mapH_mkH] at hμ'
         have hpair:=(Cpx.mkH_eq_mkH_iff (_b0 F2 (G.K j)ᶜ KSᶜ) (d+1)
           (Srel.i.f (d+1) y) (xj,xS) (Srel.i.map_Z (d+1) hy) (Prod.ext hxj hxS)).mp hμ'
         rw [_cp,Cpx.Hom.mapH_mkH,Cpx.mkH_eq_mkH_iff]
         rcases hpair with ⟨w,hw⟩;exact ⟨w.2,congrArg Prod.snd hw⟩
       have hcomp:=_lCF (_bp F2
         (Set.compl_subset_compl.mpr (by change KS ⊆ K_ins; rw [hKins_eq]; exact Set.subset_union_right))
         (_sCM (_sSM hxS')) (d+1))
         (_cp F2 (by rw [hAB_inter]:(G.K j)ᶜ ∩ KSᶜ ⊆ K_insᶜ) (d+1) μ')
       rw [LinearMap.comp_apply] at hcomp
       rw [← hcomp,hproj];exact hμS x hxS'
 constructor
 · intro k _ i hi
   have hcov_univ:(⋃ j ∈ (Finset.univ:Finset (Fin G.m)),G.K j)=Set.univ:=by
     ext x;exact ⟨fun _=>trivial,fun _=>let ⟨j,hj⟩:=G.cover_closed x;Set.mem_biUnion (Finset.mem_univ j) hj⟩
   haveI:=(hInd k Finset.univ).1 i hi
   rw [hcov_univ,Set.compl_univ] at this
   have eEmpty:SingH k i M ≃ₗ[k] RelH k i M ∅ := by
     let qHom:Cpx.Hom (SingCpx k M) (RelCpx k M ∅) :=
       { f := fun _ => (_ch k ∅ _).mkQ, comm := fun _ _ => rfl }
     exact LinearEquiv.ofBijective (qHom.mapH i)
       (_k qHom (fun _ =>
         ⟨fun a b h=>by
           have:=(Submodule.Quotient.mk_eq_zero _).mp (sub_eq_zero.mpr h)
           ext σ;by_contra hne
           have h0:(a - b) σ ≠ 0:=by rw [Finsupp.sub_apply];exact sub_ne_zero.mpr hne
           exact this σ h0 (Set.mem_range_self ⟨Pi.single 0 1,single_mem_stdSimplex ℝ 0⟩),
          fun y=>Quotient.inductionOn' y fun c=>⟨c,rfl⟩⟩) i)
   exact eEmpty.toEquiv.subsingleton_congr.mpr this
 · rcases hExist Finset.univ with ⟨μ0,hμ0⟩
   have hcov_univ:(⋃ j ∈ (Finset.univ:Finset (Fin G.m)),G.K j)=Set.univ:=by
     ext x;exact ⟨fun _=>trivial,fun _=>let ⟨j,hj⟩:=G.cover_closed x;Set.mem_biUnion (Finset.mem_univ j) hj⟩
   let qHomF2:Cpx.Hom (SingCpx F2 M) (RelCpx F2 M ∅) :=
     { f := fun _ => (_ch F2 ∅ _).mkQ, comm := fun _ _ => rfl }
   let eEmpty:SingH F2 (d+1) M ≃ₗ[F2] RelH F2 (d+1) M ∅ :=
     LinearEquiv.ofBijective (qHomF2.mapH (d+1))
       (_k qHomF2 (fun _ =>
         ⟨fun a b h=>by
           have:=(Submodule.Quotient.mk_eq_zero _).mp (sub_eq_zero.mpr h)
           ext σ;by_contra hne
           have h0:(a - b) σ ≠ 0:=by rw [Finsupp.sub_apply];exact sub_ne_zero.mpr hne
           exact this σ h0 (Set.mem_range_self ⟨Pi.single 0 1,single_mem_stdSimplex ℝ 0⟩),
          fun y=>Quotient.inductionOn' y fun c=>⟨c,rfl⟩⟩) (d+1))
   let μ':RelH F2 (d+1) M ∅ := _cp F2 (by rw [hcov_univ,Set.compl_univ]) (d+1) μ0
   refine ⟨eEmpty.symm μ',fun x => ?_⟩
   change _cp F2 (Set.empty_subset ({x}ᶜ : Set M)) (d + 1) (eEmpty (eEmpty.symm μ')) ≠ 0
   rw [eEmpty.apply_symm_apply]
   have hcomp:=_lCF (_bp F2
     (by rw [hcov_univ,Set.compl_univ]:(⋃ j ∈ (Finset.univ:Finset (Fin G.m)),G.K j)ᶜ ⊆ ∅)
     (Set.empty_subset ({x}ᶜ : Set M)) (d + 1)) μ0
   exact (hcomp.symm ▸ hμ0 x (by rw [hcov_univ];trivial))
end EulerAndVanishing
end ChernOdd

end

-- H1ListChains
section

namespace ChernAffine.ListChain

noncomputable section

variable {α β γ : Type}

abbrev C (α : Type) := List α →₀ ℤ

def gen (s : List α) : C α := Finsupp.single s 1

def extend (f : List α → C β) : C α →ₗ[ℤ] C β :=
  Finsupp.linearCombination ℤ f

@[simp] theorem extend_gen (f : List α → C β) (s : List α) :
    extend f (gen s) = f s := by
  simp [extend, gen, Finsupp.linearCombination_single]

@[simp] theorem gen_support (s : List α) : (gen s).support = {s} := by
  simp [gen]

theorem decompose (c : C α) : ∑ s ∈ c.support, c s • gen s = c := by
  simp [gen]
  exact Finsupp.sum_single c

theorem on_generators (F G : C α →ₗ[ℤ] C β) (c : C α)
    (h : ∀ s ∈ c.support, F (gen s) = G (gen s)) : F c = G c := by
  calc
    _ = F (∑ s ∈ c.support, c s • gen s) := by rw [decompose]
    _ = G (∑ s ∈ c.support, c s • gen s) := by
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun s hs => by rw [map_smul, map_smul, h s hs]
    _ = _ := by rw [decompose]

theorem support_image (F : C α →ₗ[ℤ] C β) {c : C α} {t : List β}
    (ht : t ∈ (F c).support) : ∃ s ∈ c.support, t ∈ (F (gen s)).support := by
  by_contra! h
  apply Finsupp.mem_support_iff.mp ht
  calc
    _ = (F (∑ s ∈ c.support, c s • gen s)) t := by rw [decompose]
    _ = 0 := by
      rw [map_sum, Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro s hs
      rw [map_smul, Finsupp.smul_apply, Finsupp.notMem_support_iff.mp (h s hs), smul_zero]

def prepend (a : α) : C α →ₗ[ℤ] C α := extend fun s => gen (a :: s)
def push (p : α → β) : C α →ₗ[ℤ] C β := extend fun s => gen (s.map p)

@[simp] theorem prepend_gen (a : α) (s : List α) :
    prepend a (gen s) = gen (a :: s) := extend_gen _ _
@[simp] theorem push_gen (p : α → β) (s : List α) :
    push p (gen s) = gen (s.map p) := extend_gen _ _

theorem mem_prepend {c : C α} {t : List α} {a : α}
    (h : t ∈ (prepend a c).support) : ∃ s ∈ c.support, t = a :: s := by
  obtain ⟨s,hs,ht⟩ := support_image _ h
  exact ⟨s,hs,by simpa using ht⟩

theorem push_prepend (p : α → β) (a : α) (c : C α) :
    push p (prepend a c) = prepend (p a) (push p c) := by
  apply on_generators ((push p).comp (prepend a)) ((prepend (p a)).comp (push p)) c
  simp

def bd : List α → C α
  | [] => 0
  | a :: s => gen s - prepend a (bd s)

def d : C α →ₗ[ℤ] C α := extend bd

@[simp] theorem d_nil : d (gen ([] : List α)) = 0 := by simp [d,bd]
theorem d_cons (a : α) (s : List α) :
    d (gen (a :: s)) = gen s - prepend a (d (gen s)) := by simp [d,bd]

theorem d_prepend (a : α) (c : C α) : d (prepend a c) = c - prepend a (d c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c e ih ie => simp only [map_add,ih,ie]; abel
  | single s b =>
    rw [show (Finsupp.single s b : C α) = b • gen s by simp [gen]]
    simp [d_cons,smul_sub]

theorem d_d (c : C α) : d (d c) = 0 := by
  apply on_generators (d.comp d) (0 : C α →ₗ[ℤ] C α) c
  intro s hs
  clear hs
  change d (d (gen s)) = 0
  induction s with
  | nil => simp
  | cons a s ih => rw [d_cons,map_sub,d_prepend,ih,map_zero,sub_zero,sub_self]

theorem d_push (p : α → β) (c : C α) : d (push p c) = push p (d c) := by
  apply on_generators (d.comp (push p)) ((push p).comp d) c
  intro s hs
  clear hs
  change d (push p (gen s)) = push p (d (gen s))
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [push_gen, List.map_cons,d_cons,d_cons,map_sub,push_prepend,← ih,push_gen]

theorem d_support {s t : List α} (h : t ∈ (d (gen s)).support) :
    t.length + 1 = s.length ∧ t.Sublist s := by
  classical
  induction s generalizing t with
  | nil => simp at h
  | cons a s ih =>
    rw [d_cons] at h
    rcases Finset.mem_union.mp (Finsupp.support_sub h) with h|h
    · have he : t = s := by simpa using h
      subst t
      exact ⟨rfl,List.Sublist.refl s |>.cons a⟩
    · obtain ⟨u,hu,rfl⟩ := mem_prepend h
      exact ⟨by simpa using congrArg Nat.succ (ih hu).1,(ih hu).2.cons_cons a⟩

def prismList (p q : α → β) : List α → C β
  | [] => 0
  | a :: s => prepend (p a) (prepend (q a) (push q (gen s))) - prepend (p a) (prismList p q s)

def prism (p q : α → β) : C α →ₗ[ℤ] C β := extend (prismList p q)

theorem prism_cons (p q : α → β) (a : α) (s : List α) :
    prism p q (gen (a :: s)) =
      prepend (p a) (prepend (q a) (push q (gen s))) - prepend (p a) (prism p q (gen s)) := by
  simp [prism,prismList]

theorem prism_prepend (p q : α → β) (a : α) (c : C α) :
    prism p q (prepend a c) =
      prepend (p a) (prepend (q a) (push q c)) - prepend (p a) (prism p q c) := by
  apply on_generators ((prism p q).comp (prepend a))
    ((prepend (p a)).comp ((prepend (q a)).comp (push q)) - (prepend (p a)).comp (prism p q)) c
  intro s _
  simp [prism_cons]

theorem d_prism (p q : α → β) (c : C α) :
    d (prism p q c) + prism p q (d c) = push q c - push p c := by
  apply on_generators (d.comp (prism p q) + (prism p q).comp d) (push q - push p) c
  intro s hs
  clear hs
  change d (prism p q (gen s)) + prism p q (d (gen s)) = push q (gen s) - push p (gen s)
  induction s with
  | nil => simp [prism,prismList]
  | cons a s ih =>
    have e := congrArg (prepend (p a)) ih
    rw [map_add,map_sub] at e
    rw [prism_cons,d_cons,map_sub,d_prepend,d_prepend,d_prepend,d_push,map_sub,map_sub,
        prism_prepend,← prepend_gen,push_prepend,push_prepend]
    calc
      _ = (prepend (p a) (d (prism p q (gen s))) + prepend (p a) (prism p q (d (gen s)))) +
          (prepend (q a) (push q (gen s)) - prepend (p a) (push q (gen s))) := by abel
      _ = _ := by rw [e]; abel


theorem prism_support (p q : α → β) {s : List α} {t : List β}
    (h : t ∈ (prism p q (gen s)).support) :
    t.length = s.length + 1 ∧ ∀ b ∈ t, ∃ a ∈ s, b = p a ∨ b = q a := by
  classical
  induction s generalizing t with
  | nil => simp [prism,prismList] at h
  | cons a s ih =>
    rw [prism_cons] at h
    rcases Finset.mem_union.mp (Finsupp.support_sub h) with h|h
    · have he : t = p a :: q a :: s.map q := by simpa using h
      subst t
      refine ⟨by simp, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact ⟨a,by simp,Or.inl rfl⟩
      rcases List.mem_cons.mp hb with rfl|hb
      · exact ⟨a,by simp,Or.inr rfl⟩
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
      exact ⟨x,List.mem_cons_of_mem _ hx,Or.inr rfl⟩
    · obtain ⟨u,hu,rfl⟩ := mem_prepend h
      refine ⟨by simp [(ih hu).1], ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact ⟨a,by simp,Or.inl rfl⟩
      obtain ⟨x,hx,hb⟩ := (ih hu).2 b hb
      exact ⟨x,List.mem_cons_of_mem _ hx,hb⟩

section Order
variable [LinearOrder α]

def chop (a : α) : C α →ₗ[ℤ] C α :=
  extend fun s => if a ∈ s then 0 else gen (a :: s)

theorem chop_gen (a : α) (s : List α) :
    chop a (gen s) = if a ∈ s then 0 else gen (a :: s) := extend_gen _ _

theorem chop_prepend (a : α) (c : C α) : chop a (prepend a c) = 0 := by
  apply on_generators ((chop a).comp (prepend a)) (0 : C α →ₗ[ℤ] C α) c
  simp [chop_gen]

theorem chop_d_eq (a : α) {s : List α} (ha : a ∉ s) :
    chop a (d (gen s)) = prepend a (d (gen s)) := by
  apply on_generators
  intro t ht
  rw [chop_gen, if_neg (fun h => ha ((d_support ht).2.subset h)),prepend_gen]

theorem d_chop_gen (a : α) {s : List α} (h : s.Pairwise (· < ·)) (ha : ∀ b ∈ s, a ≤ b) :
    d (chop a (gen s)) + chop a (d (gen s)) = gen s := by
  by_cases hm : a ∈ s
  · cases s with
    | nil => simp at hm
    | cons b s =>
      obtain ⟨hbs,_⟩ := List.pairwise_cons.mp h
      have hab : a = b := by
        rcases List.mem_cons.mp hm with e|e
        · exact e
        · exact ((ha b (by simp)).not_gt (hbs a e)).elim
      subst b
      have hna : a ∉ s := fun ha => (lt_irrefl a) (hbs a ha)
      rw [chop_gen,if_pos hm,map_zero,zero_add,d_cons,map_sub,chop_prepend,sub_zero,
          chop_gen,if_neg hna]
  · rw [chop_gen,if_neg hm,d_cons,chop_d_eq a hm,sub_add_cancel]

theorem d_chop (a : α) (c : C α)
    (h : ∀ s ∈ c.support, s.Pairwise (· < ·) ∧ ∀ b ∈ s, a ≤ b) :
    d (chop a c) + chop a (d c) = c := by
  apply on_generators (d.comp (chop a) + (chop a).comp d) LinearMap.id c
  exact fun s hs => d_chop_gen a (h s hs).1 (h s hs).2

def retractAt : ℕ → (C α →ₗ[ℤ] C α)
  | 0 => LinearMap.id
  | n + 1 => extend fun s =>
    if h : s.toFinset.Nonempty then chop (s.toFinset.min' h) (retractAt n (d (gen s)))
    else gen []

def retract : C α →ₗ[ℤ] C α := extend fun s => retractAt s.length (gen s)

@[simp] theorem retract_nil : retract (gen ([] : List α)) = gen [] := by
  simp [retract,retractAt]

theorem retract_step {s : List α} (h : s.toFinset.Nonempty) :
    retract (gen s) = chop (s.toFinset.min' h) (retract (d (gen s))) := by
  have hp : 0 < s.length := List.length_pos_iff.mpr (by simpa using h)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [retract,extend_gen,hn,retractAt,extend_gen,dif_pos h]
  congr 1
  apply on_generators
  intro t ht
  rw [extend_gen, show t.length = n by have := (d_support ht).1; omega]

private theorem list_length_induction {X : Type} {motive : List X → Prop} (x : List X)
    (ind : ∀ s : List X, (∀ t : List X, t.length < s.length → motive t) → motive s) : motive x :=
  (measure List.length).wf.induction x ind

theorem retract_spec (s : List α) :
    (d (retract (gen s)) = retract (d (gen s))) ∧
    ∀ t ∈ (retract (gen s)).support,
      t.length = s.length ∧ t.Pairwise (· < ·) ∧ t ⊆ s := by
  induction s using list_length_induction with
  | ind s ih =>
    by_cases h : s.toFinset.Nonempty
    · let a := s.toFinset.min' h
      have ha : a ∈ s := List.mem_toFinset.mp (Finset.min'_mem _ _)
      have le : ∀ b ∈ s, a ≤ b := fun b hb => Finset.min'_le _ b (List.mem_toFinset.mpr hb)
      have small {u : List α} (hu : u ∈ (d (gen s)).support) :
          u.length < s.length := by have := (d_support hu).1; omega
      let c := retract (d (gen s))
      have hc : ∀ u ∈ c.support,
          u.length + 1 = s.length ∧ u.Pairwise (· < ·) ∧ u ⊆ s := by
        intro u hu
        obtain ⟨v,hv,huv⟩ := support_image retract hu
        obtain ⟨hl,ho,hs⟩ := (ih v (small hv)).2 u huv
        exact ⟨by rw [hl]; exact (d_support hv).1,ho,fun _ hb => (d_support hv).2.subset (hs hb)⟩
      have hdc : d c = 0 := by
        have e : d c = retract (d (d (gen s))) := by
          apply on_generators (d.comp retract) (retract.comp d) (d (gen s))
          exact fun u hu => (ih u (small hu)).1
        rw [e,d_d,map_zero]
      rw [retract_step h]
      constructor
      · have e := d_chop a c fun u hu => ⟨(hc u hu).2.1,fun b hb => le b ((hc u hu).2.2 hb)⟩
        rw [hdc,map_zero,add_zero] at e
        exact e
      · intro t ht
        obtain ⟨u,hu,htu⟩ := support_image (chop a) ht
        rw [chop_gen] at htu
        split_ifs at htu with hm
        · simp at htu
        have he : t = a :: u := by simpa using htu
        subst t
        obtain ⟨hl,ho,hs⟩ := hc u hu
        refine ⟨hl,List.pairwise_cons.mpr ⟨?_,ho⟩,?_⟩
        · intro b hb
          exact lt_of_le_of_ne (le b (hs hb)) (fun e => hm (e.symm ▸ hb))
        · intro b hb
          rcases List.mem_cons.mp hb with rfl|hb
          · exact ha
          · exact hs hb
    · have he : s = [] := by simpa using h
      subst s
      simp

theorem d_retract (c : C α) : d (retract c) = retract (d c) := by
  apply on_generators (d.comp retract) (retract.comp d) c
  exact fun s _ => (retract_spec s).1

theorem retract_support {s t : List α} (h : t ∈ (retract (gen s)).support) :
    t.length = s.length ∧ t.Pairwise (· < ·) ∧ t ⊆ s :=
  (retract_spec s).2 t h

theorem retract_sorted {s : List α} (hs : s.Pairwise (· < ·)) :
    retract (gen s) = gen s := by
  induction s using list_length_induction with
  | ind s ih =>
    cases s with
    | nil => exact retract_nil
    | cons a t =>
      have h : (a :: t).toFinset.Nonempty := by simp
      have hmin : (a :: t).toFinset.min' h = a := by
        apply le_antisymm (Finset.min'_le _ _ (by simp))
        apply Finset.le_min'
        intro b hb
        rcases List.mem_cons.mp (List.mem_toFinset.mp hb) with rfl|hb
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hs).1 _ hb).le
      have he : retract (d (gen (a :: t))) = d (gen (a :: t)) := by
        apply on_generators retract LinearMap.id
        intro v hv
        obtain ⟨hl,hv⟩ := d_support hv
        exact ih v (by omega) (hs.sublist hv)
      have hna : a ∉ t := fun ha => (lt_irrefl a) ((List.pairwise_cons.mp hs).1 a ha)
      rw [retract_step h,he,hmin,d_cons,map_sub,chop_prepend,sub_zero,chop_gen,if_neg hna]

end Order

def trace (S : Finset (List α)) (F : C α →ₗ[ℤ] C α) : ℤ :=
  ∑ s ∈ S, (-1 : ℤ)^s.length * F (gen s) s

theorem trace_id (S : Finset (List α)) :
    trace S LinearMap.id = ∑ s ∈ S, (-1 : ℤ)^s.length := by
  simp [trace,gen]

theorem trace_localize (S T : Finset (List α)) (F : C α →ₗ[ℤ] C α) (h : T ⊆ S)
    (hz : ∀ s ∈ S, s ∉ T → F (gen s) s = 0) : trace S F = trace T F :=
  (Finset.sum_subset h (fun s hs ht => by rw [hz s hs ht,mul_zero])).symm

theorem eval_comp (S : Finset (List α)) (F : C α →ₗ[ℤ] C β)
    {c : C α} (hc : c.support ⊆ S) (t : List β) :
    F c t = ∑ s ∈ S, c s * F (gen s) t := by
  calc
    _ = (F (∑ s ∈ c.support, c s • gen s)) t := by rw [decompose]
    _ = ∑ s ∈ c.support, c s * F (gen s) t := by
      simp only [map_sum,Finsupp.finsetSum_apply,map_smul,Finsupp.smul_apply,smul_eq_mul]
    _ = _ := Finset.sum_subset hc fun s _ hs => by
      rw [Finsupp.notMem_support_iff.mp hs,zero_mul]

theorem trace_homotopy (S : Finset (List α)) (F G H : C α →ₗ[ℤ] C α)
    (hd : ∀ s ∈ S, (d (gen s)).support ⊆ S)
    (hh : ∀ s ∈ S, (H (gen s)).support ⊆ S)
    (he : ∀ s ∈ S, d (H (gen s)) + H (d (gen s)) = G (gen s) - F (gen s)) :
    trace S F = trace S G := by
  apply Eq.symm
  apply sub_eq_zero.mp
  unfold trace
  rw [← Finset.sum_sub_distrib]
  calc
    _ = (∑ s ∈ S, ∑ t ∈ S, (-1 : ℤ)^s.length * (H (gen s) t * d (gen t) s)) +
        (∑ s ∈ S, ∑ t ∈ S, (-1 : ℤ)^s.length * (d (gen s) t * H (gen t) s)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [← mul_sub, ← Finsupp.sub_apply, ← he s hs, Finsupp.add_apply,
          eval_comp S d (hh s hs),eval_comp S H (hd s hs)]
      simp only [mul_add, Finset.mul_sum]
    _ = 0 := by
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro t _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro s _
      by_cases h : s ∈ (d (gen t)).support
      · rw [← (d_support h).1,pow_succ]
        ring
      · simp [Finsupp.notMem_support_iff.mp h]

section Color
variable [LinearOrder α]

def color (p : β → α) (J : C α →ₗ[ℤ] C β) : C α →ₗ[ℤ] C α :=
  retract.comp ((push p).comp J)

theorem color_support {p : β → α} {J : C α →ₗ[ℤ] C β} {c : C α} {t : List α}
    (h : t ∈ (color p J c).support) :
    ∃ v ∈ (J c).support, t.length = v.length ∧ t.Pairwise (· < ·) ∧ t ⊆ v.map p := by
  obtain ⟨u,hu,htu⟩ := support_image retract h
  obtain ⟨v,hv,huv⟩ := support_image (push p) hu
  have he : u = v.map p := by simpa using huv
  subst u
  exact ⟨v,hv,by simpa using retract_support htu⟩

theorem color_d (p : β → α) {J : C α →ₗ[ℤ] C β} {c : C α}
    (h : d (J c) = J (d c)) :
    d (color p J c) = color p J (d c) := by
  simp only [color,LinearMap.comp_apply,d_retract,d_push,h]

omit [LinearOrder α] in
theorem d_first {a : α} {s : List α} (ha : a ∉ s) : d (gen (a :: s)) s = 1 := by
  have hn : s ∉ (prepend a (d (gen s))).support := by
    intro hs
    obtain ⟨u,_,e⟩ := mem_prepend hs
    exact ha (by rw [e];simp)
  rw [d_cons,Finsupp.sub_apply,Finsupp.notMem_support_iff.mp hn,sub_zero]
  simp [gen]

omit [LinearOrder α] in
theorem d_closed {S : Finset (List α)}
    (hs : ∀ s ∈ S, ∀ t : List α, t.Sublist s → t ∈ S) (s : List α) (h : s ∈ S) :
    (d (gen s)).support ⊆ S := fun t ht => hs s h t (d_support ht).2

theorem color_id (S : Finset (List α)) (p : β → α) (J : C α →ₗ[ℤ] C β)
    (hs : ∀ s ∈ S, s.Pairwise (· < ·))
    (hd : ∀ s ∈ S, (d (gen s)).support ⊆ S)
    (hc : ∀ s ∈ S, d (J (gen s)) = J (d (gen s)))
    (hn : J (gen []) = gen [])
    (hv : ∀ s ∈ S, ∀ v ∈ (J (gen s)).support, v.length = s.length ∧ v.map p ⊆ s)
    (s : List α) (h : s ∈ S) : color p J (gen s) = gen s := by
  induction s using list_length_induction with
  | ind s ih =>
    cases s with
    | nil => simp [color,hn]
    | cons a t =>
      let F := color p J
      let c := F (gen (a :: t))
      have he : ∀ u ∈ c.support, u = (a :: t) := by
        intro u hu
        obtain ⟨v,hvu,hl,ho,hsu⟩ := color_support (p:=p) (J:=J) hu
        have hsub : u ⊆ (a :: t) := fun _ hb => (hv _ h _ hvu).2 (hsu hb)
        exact (List.sublist_of_subperm_of_pairwise (List.subperm_of_subset ho.nodup hsub)
          ho (hs _ h)).eq_of_length (hl.trans (hv _ h _ hvu).1)
      have hce : c = c (a :: t) • gen (a :: t) := by
        classical
        ext u
        by_cases htu : u = a :: t
        · subst u; simp [gen]
        · have hz := Finsupp.notMem_support_iff.mp (fun hu => htu (he u hu))
          simp [hz,gen,Ne.symm htu]
      have hdc : d c = d (gen (a :: t)) := by
        rw [show d c = F (d (gen (a :: t))) from color_d p (hc _ h)]
        apply on_generators F LinearMap.id
        intro u hu
        exact ih u (by have := (d_support hu).1;omega) (hd _ h hu)
      have hna : a ∉ t := fun ha => (lt_irrefl a) ((List.pairwise_cons.mp (hs _ h)).1 a ha)
      have heq : c (a :: t) = 1 := by
        have e := congrArg (fun w : C α => w t) ((congrArg d hce.symm).trans hdc)
        simpa [d_first hna] using e
      exact hce.trans (by rw [heq,one_smul])

theorem trace_color_id (S : Finset (List α)) (p : β → α) (J : C α →ₗ[ℤ] C β)
    (hs : ∀ s ∈ S, s.Pairwise (· < ·))
    (hd : ∀ s ∈ S, (d (gen s)).support ⊆ S)
    (hc : ∀ s ∈ S, d (J (gen s)) = J (d (gen s)))
    (hn : J (gen []) = gen [])
    (hv : ∀ s ∈ S, ∀ v ∈ (J (gen s)).support, v.length = s.length ∧ v.map p ⊆ s) :
    trace S (color p J) = trace S LinearMap.id := by
  exact Finset.sum_congr rfl fun s h => by rw [color_id S p J hs hd hc hn hv s h];rfl

theorem trace_contiguous (S : Finset (List α)) (p q : β → α) (J : C α →ₗ[ℤ] C β)
    (hd : ∀ s ∈ S, (d (gen s)).support ⊆ S)
    (hc : ∀ s ∈ S, d (J (gen s)) = J (d (gen s)))
    (hm : ∀ s ∈ S, ∀ v ∈ (J (gen s)).support, ∀ t : List α,
      t.Pairwise (· < ·) → (∀ b ∈ t, ∃ a ∈ v, b = p a ∨ b = q a) → t ∈ S) :
    trace S (color p J) = trace S (color q J) := by
  apply trace_homotopy S _ _ (retract.comp ((prism p q).comp J)) hd
  · intro s hs t ht
    obtain ⟨u,hu,htu⟩ := support_image retract ht
    obtain ⟨v,hv,huv⟩ := support_image (prism p q) hu
    obtain ⟨_,ho,hsub⟩ := retract_support htu
    exact hm s hs v hv t ho (fun b hb => (prism_support p q huv).2 b (hsub hb))
  · intro s hs
    simp only [color,LinearMap.comp_apply,d_retract,← hc s hs,← map_add,d_prism,map_sub]

end Color

theorem exists_lift (S : Finset (List α)) (P : List α → List β → Prop)
    (hd : ∀ s ∈ S, (d (gen s)).support ⊆ S) (hn : P [] [])
    (fill : ∀ s ∈ S, s ≠ [] → ∀ c : C β, d c = 0 →
      (∀ v ∈ c.support, ∃ t ∈ (d (gen s)).support, P t v) →
      ∃ w : C β, d w = c ∧ ∀ u ∈ w.support, P s u) :
    ∃ J : C α →ₗ[ℤ] C β, J (gen []) = gen [] ∧
      ∀ s ∈ S, d (J (gen s)) = J (d (gen s)) ∧ ∀ v ∈ (J (gen s)).support, P s v := by
  classical
  have bounded : ∀ n : ℕ, ∃ J : C α →ₗ[ℤ] C β, J (gen []) = gen [] ∧
      ∀ s ∈ S, s.length ≤ n → d (J (gen s)) = J (d (gen s)) ∧
        ∀ v ∈ (J (gen s)).support, P s v := by
    intro n
    induction n with
    | zero =>
      refine ⟨extend (fun _ => gen []),by simp,?_⟩
      intro s _ hs
      have he : s = [] := by simpa using hs
      subst s
      simp [hn]
    | succ n ih =>
      obtain ⟨J,hJ,good⟩ := ih
      have step (s : List α) (hs : s ∈ S) (hl : s.length = n + 1) :
          ∃ w : C β, d w = J (d (gen s)) ∧ ∀ u ∈ w.support, P s u := by
        have small (t : List α) (ht : t ∈ (d (gen s)).support) : t.length ≤ n := by
          have := (d_support ht).1
          omega
        apply fill s hs (by intro e; rw [e] at hl;simp at hl)
        · have e : d (J (d (gen s))) = J (d (d (gen s))) := by
            apply on_generators (d.comp J) (J.comp d) (d (gen s))
            exact fun t ht => (good t (hd s hs ht) (small t ht)).1
          rw [e,d_d,map_zero]
        · intro v hv
          obtain ⟨t,ht,htv⟩ := support_image J hv
          exact ⟨t,ht,(good t (hd s hs ht) (small t ht)).2 v htv⟩
      let F (s : List α) : C β :=
        if h : s ∈ S ∧ s.length = n + 1 then (step s h.1 h.2).choose else J (gen s)
      let K := extend F
      have old (t : List α) (ht : t.length ≤ n) : K (gen t) = J (gen t) := by
        simp [K,F,show t.length ≠ n + 1 by omega]
      refine ⟨K,(old [] (by simp)).trans hJ,?_⟩
      intro s hs hl
      have hb : K (d (gen s)) = J (d (gen s)) := by
        apply on_generators
        intro t ht
        exact old t (by have := (d_support ht).1;omega)
      rw [hb]
      rcases lt_or_eq_of_le hl with hlt | he
      · rw [old s (by omega)]
        exact good s hs (by omega)
      · have hk : K (gen s) = (step s hs he).choose := by
          simp only [K,extend_gen,F,dif_pos (And.intro hs he)]
        rw [hk]
        exact (step s hs he).choose_spec
  obtain ⟨J,hJ,good⟩ := bounded (S.sup List.length)
  exact ⟨J,hJ,fun s hs => good s hs (Finset.le_sup (f:=List.length) hs)⟩

theorem fill_prism (c : C α) (hc : d c = 0) (a : α) (T : ℕ → α → α) (n : ℕ)
    (h0 : T 0 = id) (Q : List α → Prop)
    (he : ∀ v ∈ c.support, Q (a :: v.map (T n)))
    (hm : ∀ i < n, ∀ v ∈ c.support, ∀ u : List α, u.length = v.length + 1 →
      (∀ b ∈ u, ∃ x ∈ v, b = T i x ∨ b = T (i+1) x) → Q u) :
    ∃ w : C α, d w = c ∧ ∀ u ∈ w.support, Q u := by
  classical
  have path : ∀ i ≤ n, ∃ b : C α, d b = push (T i) c - c ∧ ∀ u ∈ b.support, Q u := by
    intro i hi
    induction i with
    | zero =>
      have hi : push (id : α → α) c = c := by
        apply on_generators _ LinearMap.id
        simp
      exact ⟨0,by simp [h0,hi],by simp⟩
    | succ i ih =>
      obtain ⟨b,hb,hQ⟩ := ih (by omega)
      refine ⟨b + prism (T i) (T (i+1)) c,?_,?_⟩
      · have e := d_prism (T i) (T (i+1)) c
        rw [hc,map_zero,add_zero] at e
        rw [map_add,hb,e]
        abel
      · intro u hu
        rcases Finset.mem_union.mp (Finsupp.support_add hu) with hu|hu
        · exact hQ u hu
        obtain ⟨v,hv,huv⟩ := support_image _ hu
        exact hm i (by omega) v hv u (prism_support _ _ huv).1 (prism_support _ _ huv).2
  obtain ⟨b,hb,hQ⟩ := path n le_rfl
  refine ⟨prepend a (push (T n) c) - b,?_,?_⟩
  · rw [map_sub,d_prepend,d_push,hc,map_zero,map_zero,sub_zero,hb]
    abel
  · intro u hu
    rcases Finset.mem_union.mp (Finsupp.support_sub hu) with hu|hu
    · obtain ⟨v,hv,rfl⟩ := mem_prepend hu
      obtain ⟨w,hw,hvw⟩ := support_image _ hv
      have e : v = w.map (T n) := by simpa using hvw
      rw [e]
      exact he w hw
    · exact hQ u hu

section Nerve
variable {X : Type} [LinearOrder α] [Fintype α]

def nerve (U : α → Set X) (A : Set X) : Finset (List α) := by
  classical
  exact (Finset.univ.powerset.filter (fun I : Finset α =>
    I = ∅ ∨ (A ∩ ⋂ i ∈ I, U i).Nonempty)).image (fun I => I.sort)

def weight (U : α → Set X) (A : Set X) : ℤ := by
  classical
  exact ∑ I ∈ (Finset.univ : Finset α).powerset,
    if I.Nonempty ∧ (A ∩ ⋂ i ∈ I, U i).Nonempty then (-1 : ℤ)^(I.card - 1) else 0

theorem mem_nerve {U : α → Set X} {A : Set X} {s : List α} :
    s ∈ nerve U A ↔ s.Pairwise (· < ·) ∧ (s = [] ∨ ∃ x ∈ A, ∀ i ∈ s, x ∈ U i) := by
  classical
  constructor
  · intro hs
    obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hs
    refine ⟨I.sortedLT_sort.pairwise,?_⟩
    rcases (Finset.mem_filter.mp hI).2 with rfl|⟨x,hx,hU⟩
    · simp
    · exact Or.inr ⟨x,hx,fun i hi => Set.mem_iInter₂.mp hU i (by simpa using hi)⟩
  · rintro ⟨ho,hs⟩
    apply Finset.mem_image.mpr
    refine ⟨s.toFinset, Finset.mem_filter.mpr ⟨by simp,?_⟩, ?_⟩
    · rcases hs with rfl|⟨x,hx,hU⟩
      · simp
      · exact Or.inr ⟨x,hx,Set.mem_iInter₂.mpr fun i hi => hU i (by simpa using hi)⟩
    · exact (List.toFinset_sort (· ≤ ·) ho.nodup).mpr (ho.imp fun h => le_of_lt h)

theorem nerve_d (U : α → Set X) (A : Set X) :
    ∀ s ∈ nerve U A, (d (gen s)).support ⊆ nerve U A := by
  apply d_closed
  intro s hs t ht
  obtain ⟨ho,h⟩ := mem_nerve.mp hs
  refine mem_nerve.mpr ⟨ho.sublist ht,?_⟩
  rcases h with rfl|⟨x,hx,hU⟩
  · simp at ht
    exact Or.inl ht
  · exact Or.inr ⟨x,hx,fun i hi => hU i (ht.subset hi)⟩

theorem trace_nerve (U : α → Set X) (A : Set X) :
    trace (nerve U A) LinearMap.id = 1 - weight U A := by
  classical
  rw [trace_id,nerve,Finset.sum_image,Finset.sum_filter]
  · have one : (1 : ℤ) = ∑ I ∈ (Finset.univ : Finset α).powerset,
        if I = ∅ then (1 : ℤ) else 0 := by simp
    unfold weight
    conv => rhs; lhs; rw [one]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro I _
    by_cases h : I = ∅
    · subst I; simp
    have hn := Finset.nonempty_iff_ne_empty.mpr h
    have hp := hn.card_pos
    by_cases hA : (A ∩ ⋂ i ∈ I, U i).Nonempty
    · simp only [h,hn,hA,false_or,true_and,if_true,if_false,Finset.length_sort,zero_sub]
      nth_rw 1 [show I.card = I.card - 1 + 1 by omega]
      rw [pow_succ,mul_neg_one]
    · simp [h,hA]
  · intro I _ J _ h
    simpa using congrArg List.toFinset h

def compatible (U : α → Set X) (A : Set X) (J : C α →ₗ[ℤ] C β)
    (p q : β → α) : Prop :=
  ∀ s ∈ nerve U A, ∀ v ∈ (J (gen s)).support, v ≠ [] →
    ∃ x ∈ A, ∀ a ∈ v, x ∈ U (p a) ∧ x ∈ U (q a)

theorem trace_compatible {U : α → Set X} {A : Set X} {J : C α →ₗ[ℤ] C β}
    {p q : β → α} (hc : ∀ s ∈ nerve U A, d (J (gen s)) = J (d (gen s)))
    (hm : compatible U A J p q) :
    trace (nerve U A) (color p J) = trace (nerve U A) (color q J) := by
  apply trace_contiguous _ _ _ _ (nerve_d U A) hc
  intro s hs v hv t ht htv
  apply mem_nerve.mpr
  refine ⟨ht,?_⟩
  by_cases hn : v = []
  · left
    cases t with
    | nil => rfl
    | cons a t =>
      obtain ⟨b,hb,_⟩ := htv a (by simp)
      simp [hn] at hb
  obtain ⟨x,hx,h⟩ := hm s hs v hv hn
  right
  refine ⟨x,hx,?_⟩
  intro b hb
  obtain ⟨a,ha,e⟩ := htv b hb
  rcases e with rfl|rfl
  · exact (h a ha).1
  · exact (h a ha).2

theorem nerve_mono {U : α → Set X} {A B : Set X} (h : A ⊆ B) :
    nerve U A ⊆ nerve U B := by
  intro s hs
  obtain ⟨ho,hs⟩ := mem_nerve.mp hs
  refine mem_nerve.mpr ⟨ho,hs.imp id ?_⟩
  rintro ⟨x,hx,hU⟩
  exact ⟨x,h hx,hU⟩

theorem weight_eq (U : α → Set X) (A : Set X) (J : C α →ₗ[ℤ] C β)
    (T : ℕ → β → α) (n : ℕ)
    (hc : ∀ s ∈ nerve U Set.univ, d (J (gen s)) = J (d (gen s)))
    (hn : J (gen []) = gen [])
    (hv : ∀ s ∈ nerve U Set.univ, ∀ v ∈ (J (gen s)).support,
      v.length = s.length ∧ v.map (T 0) ⊆ s)
    (hm : ∀ i < n, compatible U Set.univ J (T i) (T (i+1)))
    (ha : ∀ i < n, compatible U A J (T i) (T (i+1)))
    (hf : ∀ s ∈ nerve U Set.univ, ∀ v ∈ (J (gen s)).support,
      s ⊆ v.map (T n) → s ∈ nerve U A) :
    weight U Set.univ = weight U A := by
  have inv (B : Set X) (hb : ∀ i < n, compatible U B J (T i) (T (i+1))) :
      trace (nerve U B) (color (T n) J) = 1 - weight U B := by
    have hsub : nerve U B ⊆ nerve U Set.univ := nerve_mono (Set.subset_univ B)
    have hcb : ∀ s ∈ nerve U B, d (J (gen s)) = J (d (gen s)) :=
      fun s hs => hc s (hsub hs)
    have same : ∀ i ≤ n, trace (nerve U B) (color (T i) J) =
        trace (nerve U B) (color (T 0) J) := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih =>
        exact (trace_compatible hcb (hb i (by omega))).symm.trans (ih (by omega))
    rw [same n le_rfl,trace_color_id _ _ _ (fun s hs => (mem_nerve.mp hs).1)
        (nerve_d U B) hcb hn (fun s hs => hv s (hsub hs)),trace_nerve]
  have htr := trace_localize (nerve U Set.univ) (nerve U A) (color (T n) J)
    (nerve_mono (Set.subset_univ A)) (by
      intro s hs hno
      by_contra h
      obtain ⟨v,hv,_,_,hsub⟩ := color_support (p:=T n) (J:=J) (Finsupp.mem_support_iff.mpr h)
      exact hno (hf s hs v hv hsub))
  rw [inv _ hm,inv _ ha] at htr
  omega

theorem weight_eq_of_collapse (U : α → Set X) (A : Set X) (J : C α →ₗ[ℤ] C (α × X))
    (T : ℕ → (α × X) → α) (n : ℕ) (f : X → X)
    (hc : ∀ s ∈ nerve U Set.univ, d (J (gen s)) = J (d (gen s)))
    (hn : J (gen []) = gen [])
    (hv : ∀ s ∈ nerve U Set.univ, ∀ v ∈ (J (gen s)).support,
      v.length = s.length ∧ v.map (T 0) ⊆ s ∧
        ∀ a ∈ v, a.2 ∈ U (T 0 a) ∧ ∀ b ∈ v, f a.2 ∈ U (T n b))
    (hm : ∀ i < n, compatible U Set.univ J (T i) (T (i+1)))
    (ha : ∀ i < n, compatible U A J (T i) (T (i+1)))
    (hf : ∀ i x, x ∈ U i → f x ∈ U i → f x ∈ A) :
    weight U Set.univ = weight U A := by
  apply weight_eq U A J T n hc hn (fun s hs v h => ⟨(hv s hs v h).1,(hv s hs v h).2.1⟩) hm ha
  intro s hs v h hsub
  obtain ⟨hl,hlab,hpts⟩ := hv s hs v h
  refine mem_nerve.mpr ⟨(mem_nerve.mp hs).1,?_⟩
  cases v with
  | nil => exact Or.inl (List.length_eq_zero_iff.mp hl.symm)
  | cons a t =>
    have hmem : a ∈ a :: t := by simp
    have hfU : ∀ i ∈ s, f a.2 ∈ U i := by
      intro i hi
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (hsub hi)
      exact (hpts a hmem).2 b hb
    exact Or.inr ⟨f a.2,hf _ _ (hpts a hmem).1 (hfU _ (hlab (List.mem_map_of_mem hmem))),hfU⟩

omit [LinearOrder α] in
theorem weight_components {ι : Type} [Fintype ι] (U : α → Set X) (A : Set X)
    (B : ι → Set X) (hsub : ∀ c, B c ⊆ A)
    (h : ∀ I : Finset α, I.Nonempty → (A ∩ ⋂ i ∈ I, U i).Nonempty →
        ∃! c, (B c ∩ ⋂ i ∈ I, U i).Nonempty) :
    weight U A = ∑ c, weight U (B c) := by
  classical
  unfold weight
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I _
  split_ifs with hI
  · obtain ⟨c,hc,hu⟩ := h I hI.1 hI.2
    rw [Finset.sum_eq_single c]
    · rw [if_pos ⟨hI.1,hc⟩]
    · intro b _ hbc
      exact if_neg (fun e => hbc (hu b e.2))
    · simp
  · apply Eq.symm
    apply Finset.sum_eq_zero
    intro c _
    apply if_neg
    rintro ⟨hne,x,hx,hU⟩
    exact hI ⟨hne,x,hsub c hx,hU⟩

omit [LinearOrder α] in
theorem weight_preimage {Y : Type} (U : α → Set X) (A : Set X)
    (p : Y → X) (hp : Set.range p = A) :
    weight U A = weight (fun i => p ⁻¹' U i) Set.univ := by
  classical
  subst A
  unfold weight
  apply Finset.sum_congr rfl
  intro I _
  have he : (Set.range p ∩ ⋂ i ∈ I, U i).Nonempty ↔
      (Set.univ ∩ ⋂ i ∈ I, p ⁻¹' U i).Nonempty := by
    constructor
    · rintro ⟨x,⟨y,rfl⟩,h⟩
      exact ⟨y,Set.mem_univ _,Set.mem_iInter₂.mpr (fun i hi => Set.mem_iInter₂.mp h i hi)⟩
    · rintro ⟨y,_,h⟩
      exact ⟨p y,⟨y,rfl⟩,Set.mem_iInter₂.mpr (fun i hi => Set.mem_iInter₂.mp h i hi)⟩
  simp only [he]

end Nerve

end
end ChernAffine.ListChain

end

-- H1GoodCover
section

-- Credit: @longvvy
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/330668
-- Adapted from _aF and _bN of the merged odd-dimensional proof.
-- We prescribe a mesh bound and compute the project Euler sum on any finite good cover.

namespace ChernOdd
open OMA.S_wp_chern_s_conjecture_affine_geometry

/-- Finite affine good covers subordinate to an arbitrary positive distance bound. -/
theorem exists_fine_goodCover (n : ℕ) (M : Type) [MetricSpace M]
   [CompactSpace M] [ChartedSpace (Model n) M] (haff : AffineTransitions n M)
   (ε : ℝ) (hε : 0 < ε) :
   ∃ G : GoodCover n M, ∀ i, ∀ x ∈ G.U i, ∀ y ∈ G.U i, dist x y < ε := by
 classical
 have hchart_ball:∀ p:M,∃ ρ : ℝ,0 < ρ ∧
     Metric.closedBall (chartAt (_cE n) p p) ρ ⊆ (chartAt (_cE n) p).target:=by
   intro p
   have hmem:chartAt (_cE n) p p ∈ (chartAt (_cE n) p).target :=
     (chartAt (_cE n) p).map_source (mem_chart_source _ p)
   obtain ⟨ρ,hρ,hsub⟩:=Metric.isOpen_iff.mp (chartAt (_cE n) p).open_target _ hmem
   refine ⟨ρ / 2,half_pos hρ,le_trans (Metric.closedBall_subset_ball (half_lt_self hρ)) hsub⟩
 let ρOf (p:M) : ℝ := (hchart_ball p).choose
 have hρ_pos:∀ p,0 < ρOf p:=fun p=>(hchart_ball p).choose_spec.1
 have hρ_sub:∀ p,Metric.closedBall (chartAt (_cE n) p p) (ρOf p) ⊆
     (chartAt (_cE n) p).target:=fun p=>(hchart_ball p).choose_spec.2
 let openBallOf (p:M):Set M :=
   (chartAt (_cE n) p).source ∩
     chartAt (_cE n) p ⁻¹' Metric.ball (chartAt (_cE n) p p) (ρOf p)
 have hopen_ball:∀ p,IsOpen (openBallOf p):=fun p =>
   (chartAt (_cE n) p).continuousOn.isOpen_inter_preimage
     (chartAt (_cE n) p).open_source Metric.isOpen_ball
 have hmem_ball:∀ p,p ∈ openBallOf p:=fun p =>
   ⟨mem_chart_source _ p,Metric.mem_ball_self (hρ_pos p)⟩
 obtain ⟨pts,hpts⟩:=isCompact_univ.elim_finite_subcover openBallOf hopen_ball
   (fun p _=>Set.mem_iUnion.mpr ⟨p,hmem_ball p⟩)
 let closedBallOf (p:M):Set M :=
   (chartAt (_cE n) p).symm '' Metric.closedBall (chartAt (_cE n) p p) (ρOf p)
 have hopen_sub_closed:∀ p,openBallOf p ⊆ closedBallOf p:=by
   intro p x ⟨hxs,hx⟩
   exact ⟨chartAt (_cE n) p x,Metric.ball_subset_closedBall hx,
     (chartAt (_cE n) p).left_inv hxs⟩
 have hclosed_compact:∀ p,IsCompact (closedBallOf p):=fun p =>
   (isCompact_closedBall _ _).image_of_continuousOn
     ((chartAt (_cE n) p).symm.continuousOn.mono (hρ_sub p))
 have hclosed_sub_src:∀ p,closedBallOf p ⊆ (chartAt (_cE n) p).source:=by
   rintro p _ ⟨y,hy,rfl⟩
   exact (chartAt (_cE n) p).map_target (hρ_sub p hy)
 have hpair_leb:∀ p q:M,∃ δ : ℝ,0 < δ ∧
     ∀ z ∈ closedBallOf p ∩ closedBallOf q,
       ∃ a:_cE n ≃ᵃ[ℝ] _cE n,
         ∀ y ∈ Metric.ball z δ,y ∈ (chartAt (_cE n) p).source →
           y ∈ (chartAt (_cE n) q).source →
           chartAt (_cE n) q y=a (chartAt (_cE n) p y):=by
   intro p q
   have hcomp:IsCompact (closedBallOf p ∩ closedBallOf q) :=
     (hclosed_compact p).inter_right (hclosed_compact q).isClosed
   have hloc:∀ x ∈ closedBallOf p ∩ closedBallOf q,
       ∃ W:Set M,IsOpen W ∧ x ∈ W ∧
         ∃ a:_cE n ≃ᵃ[ℝ] _cE n,
           ∀ y ∈ W,chartAt (_cE n) q y=a (chartAt (_cE n) p y):=by
     intro x ⟨hxp,hxq⟩
     have hxs_p:x ∈ (chartAt (_cE n) p).source:=hclosed_sub_src p hxp
     have hxs_q:x ∈ (chartAt (_cE n) q).source:=hclosed_sub_src q hxq
     let e:=(chartAt (_cE n) p).symm.trans (chartAt (_cE n) q)
     have hmem_e:chartAt (_cE n) p x ∈ e.source:=by
       refine ⟨(chartAt (_cE n) p).map_source hxs_p,?_⟩
       change (chartAt (_cE n) p).symm (chartAt (_cE n) p x) ∈ (chartAt (_cE n) q).source
       rw [(chartAt (_cE n) p).left_inv hxs_p];exact hxs_q
     obtain ⟨V,hVo,hxV,hVsub,a,ha⟩:=haff p q (chartAt (_cE n) p x) hmem_e
     refine ⟨(chartAt (_cE n) p).source ∩ chartAt (_cE n) p ⁻¹' V,
       (chartAt (_cE n) p).continuousOn.isOpen_inter_preimage
         (chartAt (_cE n) p).open_source hVo,
       ⟨hxs_p,hxV⟩,a,fun y ⟨hys_p,hyV⟩ => ?_⟩
     have hval:=ha hyV
     change chartAt (_cE n) q ((chartAt (_cE n) p).symm (chartAt (_cE n) p y)) =
       a (chartAt (_cE n) p y) at hval
     rwa [(chartAt (_cE n) p).left_inv hys_p] at hval
   let W (x:(closedBallOf p ∩ closedBallOf q:Set M)):Set M:=(hloc x.1 x.2).choose
   have hWo:∀ x,IsOpen (W x):=fun x=>(hloc x.1 x.2).choose_spec.1
   have hWm:∀ x,x.1 ∈ W x:=fun x=>(hloc x.1 x.2).choose_spec.2.1
   obtain ⟨δ,hδ,hleb⟩:=lebesgue_number_lemma_of_metric hcomp hWo
     (fun x hx=>Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hWm ⟨x,hx⟩⟩)
   refine ⟨δ,hδ,fun z hz => ?_⟩
   obtain ⟨x,hx⟩:=hleb z hz
   obtain ⟨a,ha⟩:=(hloc x.1 x.2).choose_spec.2.2
   exact ⟨a,fun y hy _ _=>ha y (hx hy)⟩
 let δPair (pq:M × M) : ℝ := (hpair_leb pq.1 pq.2).choose
 have hδPair_pos:∀ pq,0 < δPair pq:=fun pq=>(hpair_leb pq.1 pq.2).choose_spec.1
 let δ₀ : ℝ :=
   if hne:(pts ×ˢ pts).Nonempty then
     (pts ×ˢ pts).inf' hne δPair
   else 1
 have hδ₀_pos:0 < δ₀ := by
   dsimp [δ₀];split_ifs with hne
   · exact (Finset.lt_inf'_iff hne).mpr fun pq _=>hδPair_pos pq
   · norm_num
 have hδ₀_le:∀ p ∈ pts,∀ q ∈ pts,δ₀ ≤ δPair (p,q):=by
   intro p hp q hq
   have hmem:(p,q) ∈ pts ×ˢ pts:=Finset.mem_product.mpr ⟨hp,hq⟩
   dsimp [δ₀];rw [dif_pos ⟨(p,q),hmem⟩]
   exact Finset.inf'_le δPair hmem
 let δ := min δ₀ ε
 have hδ_pos : 0 < δ := lt_min hδ₀_pos hε
 have hδ_bound : δ ≤ ε := min_le_right _ _
 have hδ_le : ∀ p ∈ pts, ∀ q ∈ pts, δ ≤ δPair (p,q) :=
   fun p hp q hq => le_trans (min_le_left _ _) (hδ₀_le p hp q hq)
 have hsmall:∀ x:M,∃ (p:M) (r : ℝ),p ∈ pts ∧ 0 < r ∧ x ∈ openBallOf p ∧
     Metric.ball (chartAt (_cE n) p x) r ⊆ (chartAt (_cE n) p).target ∧
     (chartAt (_cE n) p).symm '' Metric.ball (chartAt (_cE n) p x) r ⊆
       openBallOf p ∩ Metric.ball x (δ / 3):=by
   intro x
   have hxmem:x ∈ ⋃ p ∈ pts,openBallOf p:=hpts (Set.mem_univ x)
   rcases Set.mem_iUnion₂.mp hxmem with ⟨p,hp,hxp⟩
   have hxs:x ∈ (chartAt (_cE n) p).source:=hxp.1
   have hyt:chartAt (_cE n) p x ∈ (chartAt (_cE n) p).target :=
     (chartAt (_cE n) p).map_source hxs
   let Gset:Set M:=openBallOf p ∩ Metric.ball x (δ / 3)
   have hGo:IsOpen Gset:=(hopen_ball p).inter Metric.isOpen_ball
   have hxG:x ∈ Gset:=⟨hxp,Metric.mem_ball_self (by linarith)⟩
   have hpre_open:IsOpen ((chartAt (_cE n) p).target ∩
       (chartAt (_cE n) p).symm ⁻¹' Gset) :=
     (chartAt (_cE n) p).symm.continuousOn.isOpen_inter_preimage
       (chartAt (_cE n) p).open_target hGo
   have hmem_pre:chartAt (_cE n) p x ∈ (chartAt (_cE n) p).target ∩
       (chartAt (_cE n) p).symm ⁻¹' Gset :=
     ⟨hyt, by change (chartAt (_cE n) p).symm (chartAt (_cE n) p x) ∈ Gset
              rw [(chartAt (_cE n) p).left_inv hxs];exact hxG⟩
   obtain ⟨r,hr,hsub⟩:=Metric.isOpen_iff.mp hpre_open _ hmem_pre
   exact ⟨p,r,hp,hr,hxp,fun y hy=>(hsub hy).1,by rintro _ ⟨y,hy,rfl⟩;exact (hsub hy).2⟩
 let pOf (x:M):M:=(hsmall x).choose
 let rOf (x:M) : ℝ := (hsmall x).choose_spec.choose
 have hpOf_mem:∀ x,pOf x ∈ pts:=fun x=>(hsmall x).choose_spec.choose_spec.1
 have hrOf_pos:∀ x,0 < rOf x:=fun x=>(hsmall x).choose_spec.choose_spec.2.1
 have hx_open:∀ x,x ∈ openBallOf (pOf x):=fun x=>(hsmall x).choose_spec.choose_spec.2.2.1
 have hrOf_tgt:∀ x,Metric.ball (chartAt (_cE n) (pOf x) x) (rOf x) ⊆
     (chartAt (_cE n) (pOf x)).target:=fun x=>(hsmall x).choose_spec.choose_spec.2.2.2.1
 have hrOf_sub:∀ x,(chartAt (_cE n) (pOf x)).symm ''
     Metric.ball (chartAt (_cE n) (pOf x) x) (rOf x) ⊆
     openBallOf (pOf x) ∩ Metric.ball x (δ / 3):=fun x=>(hsmall x).choose_spec.choose_spec.2.2.2.2
 let innerOpen (x:M):Set M :=
   (chartAt (_cE n) (pOf x)).source ∩
     chartAt (_cE n) (pOf x) ⁻¹' Metric.ball (chartAt (_cE n) (pOf x) x) (rOf x / 2)
 have hio_open:∀ x,IsOpen (innerOpen x):=fun x =>
   (chartAt (_cE n) (pOf x)).continuousOn.isOpen_inter_preimage
     (chartAt (_cE n) (pOf x)).open_source Metric.isOpen_ball
 have hio_mem:∀ x,x ∈ innerOpen x:=fun x =>
   ⟨(hx_open x).1,Metric.mem_ball_self (half_pos (hrOf_pos x))⟩
 obtain ⟨S,hS⟩:=isCompact_univ.elim_finite_subcover innerOpen hio_open
   (fun x _=>Set.mem_iUnion.mpr ⟨x,hio_mem x⟩)
 let eFin:=S.equivFin
 refine ⟨{
   m:=S.card
   base:=fun i=>pOf (eFin.symm i).1
   center:=fun i=>chartAt (_cE n) (pOf (eFin.symm i).1) (eFin.symm i).1
   radius:=fun i=>rOf (eFin.symm i).1
   innerRadius:=fun i=>rOf (eFin.symm i).1 / 2
   radius_pos:=fun i=>hrOf_pos _
   innerRadius_pos:=fun i=>half_pos (hrOf_pos _)
   innerRadius_lt:=fun i=>half_lt_self (hrOf_pos _)
   ball_subset_target:=fun i=>hrOf_tgt _
   cover_closed:=fun x=>by
     rcases Set.mem_iUnion₂.mp (hS (Set.mem_univ x)) with ⟨y,hy,hxy⟩
     refine ⟨eFin ⟨y,hy⟩,?_⟩
     simp only [Equiv.symm_apply_apply]
     exact ⟨chartAt (_cE n) (pOf y) x,Metric.ball_subset_closedBall hxy.2,
       (chartAt (_cE n) (pOf y)).left_inv hxy.1⟩
   aff_transition:=fun i j=>by
     set xi:=(eFin.symm i).1
     set xj:=(eFin.symm j).1
     set Ui:=(chartAt (_cE n) (pOf xi)).symm ''
       Metric.ball (chartAt (_cE n) (pOf xi) xi) (rOf xi)
     set Uj:=(chartAt (_cE n) (pOf xj)).symm ''
       Metric.ball (chartAt (_cE n) (pOf xj) xj) (rOf xj)
     by_cases hne:(Ui ∩ Uj).Nonempty
     · rcases hne with ⟨z,hzi,hzj⟩
       have hz_open_i:z ∈ openBallOf (pOf xi):=(hrOf_sub xi hzi).1
       have hz_open_j:z ∈ openBallOf (pOf xj):=(hrOf_sub xj hzj).1
       have hz_closed:z ∈ closedBallOf (pOf xi) ∩ closedBallOf (pOf xj) :=
         ⟨hopen_sub_closed _ hz_open_i,hopen_sub_closed _ hz_open_j⟩
       obtain ⟨a,ha⟩:=(hpair_leb (pOf xi) (pOf xj)).choose_spec.2 z hz_closed
       refine ⟨a,fun y ⟨hyi,hyj⟩ => ?_⟩
       have hy_dist:y ∈ Metric.ball z (δPair (pOf xi,pOf xj)):=by
         rw [Metric.mem_ball]
         have h1:dist y xi < δ / 3:=Metric.mem_ball.mp (hrOf_sub xi hyi).2
         have h2:dist z xi < δ / 3:=Metric.mem_ball.mp (hrOf_sub xi hzi).2
         have h3 : δ ≤ δPair (pOf xi,pOf xj):=hδ_le _ (hpOf_mem xi) _ (hpOf_mem xj)
         calc dist y z ≤ dist y xi+dist xi z:=dist_triangle y xi z
           _=dist y xi+dist z xi:=by rw [dist_comm xi z]
           _ < δ / 3 + δ / 3:=by linarith
           _ < δ := by linarith
           _ ≤ δPair (pOf xi,pOf xj):=h3
       exact ha y hy_dist (hrOf_sub xi hyi).1.1 (hrOf_sub xj hyj).1.1
     · exact ⟨AffineEquiv.refl ℝ (_cE n),fun y hy=>absurd ⟨y,hy⟩ hne⟩ },?_⟩
 intro i x hx y hy
 let xi := (eFin.symm i).1
 have h1 : dist x xi < δ / 3 := Metric.mem_ball.mp (hrOf_sub xi hx).2
 have h2 : dist y xi < δ / 3 := Metric.mem_ball.mp (hrOf_sub xi hy).2
 exact lt_of_le_of_lt (dist_triangle_right x y xi) (by linarith)

theorem exists_goodCover (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (Model n) M]
    (haff : AffineTransitions n M) : Nonempty (GoodCover n M) := by
  have : TopologicalSpace.MetrizableSpace M :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable M
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  exact ⟨(exists_fine_goodCover n M haff 1 zero_lt_one).choose⟩

end ChernOdd

namespace ChernAffine
open ChernOdd ListChain OMA.S_wp_chern_s_conjecture_affine_geometry

/-- The good cover used in the nerve sum need not be the auxiliary affine ball cover
used to establish dimension vanishing. Empty members and disconnected spaces are allowed. -/
theorem eulerCharacteristic_eq_weight {n : ℕ} {M ι : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (Model n) M]
    [Fintype ι] (hn : 0 < n) (haff : AffineTransitions n M) (U : ι → Set M)
    (ho : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (hgood : ∀ I : Finset ι, I.Nonempty → (⋂ i ∈ I, U i).Nonempty →
      ContractibleSpace (⋂ i ∈ I, U i)) :
    eulerCharacteristic n M = weight U Set.univ := by
  classical
  obtain ⟨G⟩ := exists_goodCover n M haff
  let I : Finset ι := Finset.univ
  let N := max (I.card+1) (n+1)
  have hc : (⋃ i ∈ I, U i) = Set.univ := by
    ext x
    simp [I,hcov x]
  have hhomeo : (⋃ i ∈ I, U i : Set M) ≃ₜ M :=
    { toFun := fun x => x.1
      invFun := fun x => ⟨x, by rw [hc];trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk (fun x => by rw [hc];trivial) }
  have hv := (_a G hn).1 ℚ
  have hs := _u ℚ I U (fun i _ => ho i) (fun J _ => hgood J)
  calc
    eulerCharacteristic n M = _cm ℚ (n+1) M := by
      exact Finset.sum_congr rfl fun i _ =>
        congrArg (fun m : ℕ => (-1 : ℤ)^i * (m : ℤ)) (_z ℚ i M)
    _ = _cm ℚ N M := by
      unfold _cm
      refine Finset.sum_subset (Finset.range_mono (le_max_right (I.card+1) (n+1))) fun i _ hi => ?_
      have hgt : n < i := by simp only [Finset.mem_range,not_lt] at hi;omega
      have := hv i hgt
      simp [Module.finrank_zero_of_subsingleton]
    _ = _bl I U := by
      rw [← hs.2.2 N (lt_of_lt_of_le (Nat.lt_succ_self I.card) (le_max_left _ _))]
      unfold _cm
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearEquiv.finrank_eq (SingH.ofHomotopyEquiv ℚ i hhomeo.toHomotopyEquiv)]
    _ = weight U Set.univ := by
      simp only [_bl,I,weight,Set.univ_inter]

theorem eulerCharacteristic_eq_affineCover_weight {n : ℕ} {M : Type} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (Model n) M]
    (hn : 0 < n) (haff : AffineTransitions n M) (G : GoodCover n M) :
    eulerCharacteristic n M = weight G.U Set.univ :=
  eulerCharacteristic_eq_weight hn haff G.U G.isOpen_U G.cover_U G.inter_U_contractible

end ChernAffine

end

-- H1Coloring
section

namespace ChernAffine.ListChain

/-- A fixed finite discretization that works for every tuple in a filling. -/
theorem exists_time_mesh {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (u : ℕ → unitInterval),
      u 0 = 0 ∧ u N = 1 ∧ ∀ i < N, dist (u i) (u (i+1)) < ε := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  have hp : (0 : ℝ) < n+1 := by positivity
  let u (i : ℕ) : unitInterval :=
    ⟨(min i (n+1) : ℕ) / (n+1 : ℝ), by
      refine ⟨by positivity, (div_le_one hp).mpr ?_⟩
      exact_mod_cast min_le_right i (n+1)⟩
  refine ⟨n+1,u,?_,?_,?_⟩
  · apply Subtype.ext
    simp [u]
  · apply Subtype.ext
    simp [u,hp.ne']
  · intro i hi
    have h1 : min i (n+1) = i := min_eq_left hi.le
    have h2 : min (i+1) (n+1) = i+1 := min_eq_left hi
    change dist (u i).val (u (i+1)).val < ε
    simp only [u,h1,h2,Real.dist_eq,Nat.cast_add,Nat.cast_one]
    rw [← sub_div,show (i : ℝ) - (i+1) = -1 by ring,neg_div,abs_neg,
        abs_of_pos (one_div_pos.mpr hp)]
    exact hn

variable {X α : Type} [MetricSpace X] [LinearOrder α] [Fintype α]

/-- Every labeled tuple has small mesh and all entries lie in every chart
named by a label. A face meeting A is filled entirely inside A. -/
def ControlledLift (U : α → Set X) (A : Set X) (ε : ℝ)
    (J : C α →ₗ[ℤ] C (α × X)) : Prop :=
  J (gen []) = gen [] ∧
  ∀ s ∈ nerve U Set.univ, d (J (gen s)) = J (d (gen s)) ∧
    ∀ v ∈ (J (gen s)).support,
      v.length = s.length ∧ v.map Prod.fst ⊆ s ∧
      (∀ a ∈ v, ∀ b ∈ v, a.2 ∈ U b.1 ∧ dist a.2 b.2 < ε) ∧
      (s ∈ nerve U A → ∀ a ∈ v, a.2 ∈ A)

omit [LinearOrder α] [Fintype α] in
theorem motion_colors [CompactSpace X] {U : α → Set X}
    (ho : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    {F : unitInterval × X → X} (hF : Continuous F) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ c : unitInterval → X → α,
      ∀ t t' x y, dist t t' < ε → dist x y < ε → F (t,x) ∈ U (c t' y) := by
  have hcover : Set.univ ⊆ ⋃ i, F ⁻¹' U i := by
    intro z _
    obtain ⟨i,hi⟩ := hcov (F z)
    exact Set.mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨ε,hε,h⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun i => (ho i).preimage hF) hcover
  choose c hc using fun z => h z (Set.mem_univ _)
  refine ⟨ε,hε,fun t x => c (t,x),?_⟩
  intro t t' x y ht hx
  exact hc (t',y) (show (t,x) ∈ Metric.ball (t',y) ε from
    Metric.mem_ball.mpr (max_lt ht hx))

/-- The first coloring reads the labels. Each subsequent coloring reads the
point coordinate at a mesh time. Every two successive colorings have a
common witness in the ambient space and, for the restricted trace, in A. -/
theorem weight_eq_of_motion [CompactSpace X] (U : α → Set X) (A : Set X)
    (ho : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (F : unitInterval × X → X) (hF : Continuous F) (h0 : ∀ x, F (0,x) = x)
    (hA : ∀ t x, x ∈ A → F (t,x) ∈ A)
    (hf : ∀ i x, x ∈ U i → F (1,x) ∈ U i → F (1,x) ∈ A)
    (hJ : ∀ ε > 0, ∃ J, ControlledLift U A ε J) :
    weight U Set.univ = weight U A := by
  obtain ⟨ε,hε,c,hc⟩ := motion_colors ho hcov hF
  obtain ⟨N,u,hu0,hu1,hu⟩ := exists_time_mesh hε
  obtain ⟨J,hjn,hj⟩ := hJ ε hε
  let T : ℕ → (α × X) → α
    | 0 => Prod.fst
    | i+1 => fun a => c (u i) a.2
  have ht (t : unitInterval) : dist t t < ε := by simpa using hε
  have compat (B : Set X) (hb : ∀ t x, x ∈ B → F (t,x) ∈ B)
      (hvB : ∀ s ∈ nerve U B, ∀ v ∈ (J (gen s)).support, ∀ a ∈ v, a.2 ∈ B) :
      ∀ i < N+1, compatible U B J (T i) (T (i+1)) := by
    intro i hi s hs v hv hne
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil v hne
    have hx := hvB s hs v hv a ha
    have small := ((hj s (nerve_mono (Set.subset_univ B) hs)).2 v hv).2.2.1 a ha
    cases i with
    | zero =>
      refine ⟨a.2,hx,?_⟩
      intro b hbh
      refine ⟨(small b hbh).1,?_⟩
      change a.2 ∈ U (c (u 0) b.2)
      simpa only [hu0,h0] using hc (u 0) (u 0) a.2 b.2 (ht _) (small b hbh).2
    | succ i =>
      refine ⟨F (u i,a.2),hb _ _ hx,?_⟩
      intro b hbh
      exact ⟨hc (u i) (u i) _ _ (ht _) (small b hbh).2,
        hc (u i) (u (i+1)) _ _ (hu i (by omega)) (small b hbh).2⟩
  apply weight_eq_of_collapse U A J T (N+1) (fun x => F (1,x))
    (fun s hs => (hj s hs).1) hjn _ _ _ hf
  · intro s hs v hv
    obtain ⟨hl,hlab,hpts,_⟩ := (hj s hs).2 v hv
    refine ⟨hl,hlab,fun a ha => ⟨(hpts a ha a ha).1,?_⟩⟩
    intro b hb
    change F (1,a.2) ∈ U (c (u N) b.2)
    rw [hu1]
    exact hc 1 1 _ _ (ht 1) (hpts a ha b hb).2
  · exact compat Set.univ (fun _ _ _ => Set.mem_univ _) (fun _ _ _ _ _ _ => Set.mem_univ _)
  · exact compat A hA fun s hs v hv =>
      ((hj s (nerve_mono (Set.subset_univ A) hs)).2 v hv).2.2.2 hs

/-- Compactness turns collapse near every fixed point into a single
distance bound, including when there are no fixed points. -/
theorem exists_contact_radius [CompactSpace X] {f : X → X} {A : Set X}
    (hf : Continuous f) (hcollapse : ∀ x, f x = x → x ∈ interior (f ⁻¹' A)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, dist x (f x) < ε → f x ∈ A := by
  let K := (interior (f ⁻¹' A))ᶜ
  have hk : IsCompact K := isOpen_interior.isClosed_compl.isCompact
  have hpos : ∀ x ∈ K, 0 < dist x (f x) :=
    fun x hx => dist_pos.mpr (fun he => hx (hcollapse x he.symm))
  obtain ⟨ε,hε,h⟩ := hk.exists_forall_le' (continuous_id.dist hf).continuousOn hpos
  refine ⟨ε,hε,?_⟩
  intro x hx
  have hi : x ∈ interior (f ⁻¹' A) := by
    by_contra hn
    exact (h x hn).not_gt hx
  change x ∈ f ⁻¹' A
  exact interior_subset hi

end ChernAffine.ListChain

end

-- H1Filling
section

namespace ChernAffine.ListChain

open Set Filter Topology

variable {X α : Type} [MetricSpace X] [LinearOrder α]

/-- Short tuples stay short when their entries move to adjacent mesh times.
We only need uniformity on finitely many compact chart pieces. -/
private theorem filling_radii {K : α → Set X} (hK : ∀ i, IsCompact (K i))
    (S : Finset (List α)) (F : List α → unitInterval × X → X)
    (hF : ∀ s ∈ S, ∀ i ∈ s, ContinuousOn (F s) (univ ×ˢ K i))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℕ → ℝ, (∀ k, 0 < r k ∧ r k ≤ ε) ∧
      ∀ s ∈ S, ∀ k, k+1 = s.length → ∀ i ∈ s,
      ∀ t t' : unitInterval, ∀ x ∈ K i, ∀ y ∈ K i,
        dist t t' < r k → dist x y < r k → dist (F s (t,x)) (F s (t',y)) < r s.length := by
  classical
  have step (e : ℝ) (he : 0 < e) :
      ∃ δ : ℝ, 0 < δ ∧ δ < e ∧ ∀ s ∈ S, ∀ i ∈ s.toFinset,
      ∀ t t' : unitInterval, ∀ x ∈ K i, ∀ y ∈ K i,
        dist t t' < δ → dist x y < δ → dist (F s (t,x)) (F s (t',y)) < e := by
    have H : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ s ∈ S, ∀ i ∈ s.toFinset,
        ∀ t t' : unitInterval, ∀ x ∈ K i, ∀ y ∈ K i,
          dist t t' < δ → dist x y < δ → dist (F s (t,x)) (F s (t',y)) < e := by
      apply (eventually_all_finset S).mpr
      intro s hs
      apply (eventually_all_finset s.toFinset).mpr
      intro i hi
      have h := (isCompact_univ.prod (hK i)).uniformContinuousOn_of_continuous
        (hF s hs i (List.mem_toFinset.mp hi))
      obtain ⟨b,hb,hb'⟩ := Metric.uniformContinuousOn_iff.mp h e he
      filter_upwards [(eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds] with δ hδ
      intro t t' x hx y hy ht hxy
      exact hb' (t,x) ⟨mem_univ _,hx⟩ (t',y) ⟨mem_univ _,hy⟩
        (lt_trans (max_lt ht hxy) hδ)
    have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    exact (hpos.and (((eventually_lt_nhds he).filter_mono nhdsWithin_le_nhds).and H)).exists
  let f (e : ℝ) := if he : 0 < e then (step e he).choose else 1
  have hiter (k : ℕ) : 0 < f^[k] ε ∧ f^[k] ε ≤ ε := by
    induction k with
    | zero => exact ⟨hε,le_rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have e : f (f^[k] ε) = (step _ ih.1).choose := dif_pos ih.1
      rw [e]
      exact ⟨(step _ ih.1).choose_spec.1,(step _ ih.1).choose_spec.2.1.le.trans ih.2⟩
  let m := S.sup List.length
  refine ⟨fun j => f^[m-j] ε,fun j => hiter (m-j),?_⟩
  intro s hs k hk i hi t t' x hx y hy ht hxy
  have hm : s.length ≤ m := Finset.le_sup (f:=List.length) hs
  have hpos := (hiter (m-s.length)).1
  have he : f^[m-k] ε = (step _ hpos).choose := by
    rw [show m-k = (m-s.length)+1 by omega,Function.iterate_succ_apply']
    exact dif_pos hpos
  simp only [he] at ht hxy
  exact (step _ hpos).choose_spec.2.2 s hs i (List.mem_toFinset.mpr hi) t t' x hx y hy ht hxy

variable [Fintype α]

private def Fits (K : α → Set X) (U : α → Set X) (A : Set X) (r : ℕ → ℝ)
    (s : List α) (v : List (α × X)) : Prop :=
  v.length = s.length ∧ v.map Prod.fst ⊆ s ∧
  (∀ a ∈ v, ∀ b ∈ v, a.2 ∈ K b.1 ∧ dist a.2 b.2 < r s.length) ∧
  (s ∈ nerve U A → ∀ a ∈ v, a.2 ∈ A)

/-- Contract a cycle on each nerve face to a chosen common point.
The compact pieces K provide uniform control of the time and space meshes.
Only the labeled tuples occurring in the cycle must be controlled. -/
theorem controlledLift_of_contractions (U K : α → Set X) (A : Set X)
    (hK : ∀ i, IsCompact (K i)) (hKU : ∀ i, K i ⊆ U i)
    (p : List α → X) (hp : ∀ s ∈ nerve U univ, ∀ i ∈ s, p s ∈ K i)
    (hpA : ∀ s ∈ nerve U A, s ≠ [] → p s ∈ A)
    (F : List α → unitInterval × X → X)
    (hF : ∀ s ∈ nerve U univ, ∀ i ∈ s, ContinuousOn (F s) (univ ×ˢ K i))
    (h0 : ∀ s ∈ nerve U univ, ∀ x, F s (0,x) = x)
    (h1 : ∀ s ∈ nerve U univ, ∀ i ∈ s, ∀ x ∈ K i, F s (1,x) = p s)
    (hstay : ∀ s ∈ nerve U univ, ∀ i ∈ s, ∀ x ∈ K i, ∀ t, F s (t,x) ∈ K i)
    (hA : ∀ s ∈ nerve U A, ∀ i ∈ s, ∀ x ∈ K i, x ∈ A → ∀ t, F s (t,x) ∈ A)
    (ε : ℝ) (hε : 0 < ε) : ∃ J, ControlledLift U A ε J := by
  classical
  obtain ⟨r,hr,hcontrol⟩ := filling_radii hK _ F hF ε hε
  have fill : ∀ s ∈ nerve U univ, s ≠ [] → ∀ c : C (α × X), d c = 0 →
      (∀ v ∈ c.support, ∃ t ∈ (d (gen s)).support, Fits K U A r t v) →
      ∃ w : C (α × X), d w = c ∧ ∀ u ∈ w.support, Fits K U A r s u := by
    intro s hs hn c hc hv
    let k := s.length - 1
    have hk : k+1 = s.length := Nat.sub_add_cancel (List.length_pos_iff.mpr hn)
    obtain ⟨N,u,hu0,hu1,hu⟩ := exists_time_mesh (hr k).1
    let T (j : ℕ) (b : α × X) : α × X := (b.1, F s (u j,b.2))
    have ht0 : T 0 = id := by funext b; simp [T, hu0, h0 s hs]
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil s hn
    have prop (v : List (α × X)) (h : v ∈ c.support) :
        v.length + 1 = s.length ∧ (∀ b ∈ v, b.1 ∈ s) ∧
        (∀ b ∈ v, ∀ e ∈ v, b.2 ∈ K e.1 ∧ dist b.2 e.2 < r k) ∧
        (s ∈ nerve U A → ∀ b ∈ v, b.2 ∈ A) := by
      obtain ⟨t,ht,hl,hlab,hpts,hz⟩ := hv v h
      obtain ⟨hlt,hsub⟩ := d_support ht
      rw [show t.length = k by omega] at hpts
      exact ⟨by omega,fun _ hb => hsub.subset (hlab (List.mem_map_of_mem hb)),hpts,
        fun hsa => hz (nerve_d U A s hsa ht)⟩
    apply fill_prism c hc (a,p s) T N ht0
    · intro v h
      obtain ⟨hl,hlab,hpts,_⟩ := prop v h
      have he : ∀ b ∈ ((a,p s) :: v.map (T N)), b.1 ∈ s ∧ b.2 = p s := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl|hb
        · exact ⟨ha,rfl⟩
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp hb
        refine ⟨hlab e he,?_⟩
        change F s (u N,e.2) = p s
        rw [hu1]
        exact h1 s hs _ (hlab e he) _ (hpts e he e he).1
      refine ⟨by simpa using hl,?_,?_,?_⟩
      · intro i hi
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hi
        exact (he b hb).1
      · intro b hb e he'
        rw [(he b hb).2,(he e he').2,dist_self]
        exact ⟨hp s hs _ (he e he').1,(hr _).1⟩
      · intro hsa b hb
        rw [(he b hb).2]
        exact hpA s hsa hn
    · intro j hj v hv' w hl hw
      obtain ⟨hlv,hlab,hpts,hz⟩ := prop v hv'
      have entry : ∀ b ∈ w, ∃ e ∈ v, ∃ l : ℕ, (l = j ∨ l = j+1) ∧ b = T l e := by
        intro b hb
        obtain ⟨e,he,heq⟩ := hw b hb
        rcases heq with heq|heq
        · exact ⟨e,he,j,Or.inl rfl,heq⟩
        · exact ⟨e,he,j+1,Or.inr rfl,heq⟩
      refine ⟨hl.trans hlv,?_,?_,?_⟩
      · intro i hi
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hi
        obtain ⟨e,he,l,_,rfl⟩ := entry b hb
        exact hlab e he
      · intro b hb g hg
        obtain ⟨e,he,l,hle,rfl⟩ := entry b hb
        obtain ⟨z,hz',m,hm,rfl⟩ := entry g hg
        have htime : dist (u l) (u m) < r k := by
          rcases hle with rfl|rfl <;> rcases hm with rfl|rfl
          · simpa using (hr k).1
          · exact hu _ hj
          · rw [dist_comm]; exact hu _ hj
          · simpa using (hr k).1
        exact ⟨hstay s hs _ (hlab z hz') _ (hpts e he z hz').1 _,
          hcontrol s hs k hk _ (hlab z hz') (u l) (u m)
            _ (hpts e he z hz').1 _ (hpts z hz' z hz').1 htime (hpts e he z hz').2⟩
      · intro hsa b hb
        obtain ⟨e,he,l,_,rfl⟩ := entry b hb
        exact hA s hsa _ (hlab e he) _ (hpts e he e he).1 (hz hsa e he) _
  obtain ⟨J,hjn,hj⟩ := exists_lift (nerve U univ) (Fits K U A r)
    (nerve_d U univ) (by simp [Fits]) fill
  refine ⟨J,hjn,?_⟩
  intro s hs
  refine ⟨(hj s hs).1,?_⟩
  intro v hv
  obtain ⟨hl,hlab,hpts,hz⟩ := (hj s hs).2 v hv
  exact ⟨hl,hlab,fun a ha b hb =>
    ⟨hKU b.1 (hpts a ha b hb).1,lt_of_lt_of_le (hpts a ha b hb).2 (hr _).2⟩,hz⟩

end ChernAffine.ListChain

end

-- H1ControlledLift
section

namespace ChernAffine.ListChain

open Set ChernOdd OMA.S_wp_chern_s_conjecture_affine_geometry

variable {n : ℕ} {M : Type} [MetricSpace M]

/-- Straight interpolation in a fixed chart. -/
private noncomputable def slide (e : OpenPartialHomeomorph M (Model n)) (p : M)
    (z : unitInterval × M) : M :=
  e.symm (AffineMap.lineMap (e z.2) (e p) (z.1 : ℝ))

private theorem slide_mem {e : OpenPartialHomeomorph M (Model n)}
    {K : Set M} (hK : K ⊆ e.source) (hc : Convex ℝ (e '' K)) {x p : M}
    (hx : x ∈ K) (hp : p ∈ K) (t : unitInterval) :
    slide e p (t,x) ∈ K ∧ e (slide e p (t,x)) =
      AffineMap.lineMap (e x) (e p) (t : ℝ) := by
  obtain ⟨y,hy,he⟩ := hc.lineMap_mem (mem_image_of_mem e hx) (mem_image_of_mem e hp) t.property
  have eq : slide e p (t,x) = y := by
    change e.symm (AffineMap.lineMap (e x) (e p) (t : ℝ)) = y
    rw [← he,e.left_inv (hK hy)]
  rw [eq]
  exact ⟨hy,he⟩

private theorem slide_continuous {e : OpenPartialHomeomorph M (Model n)}
    {K : Set M} (hK : K ⊆ e.source) (hc : Convex ℝ (e '' K)) {p : M}
    (hp : p ∈ K) : ContinuousOn (slide e p) (univ ×ˢ K) := by
  have h : ContinuousOn (fun z : unitInterval × M =>
      AffineMap.lineMap (e z.2) (e p) (z.1 : ℝ)) (univ ×ˢ K) := by
    simp only [AffineMap.lineMap_apply_module]
    have ht : Continuous (fun z : unitInterval × M => (z.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ht).continuousOn.smul
      (e.continuousOn.comp continuous_snd.continuousOn (fun _ hz => hK hz.2))).add
      (ht.continuousOn.smul continuousOn_const)
  apply e.symm.continuousOn.comp h
  intro z hz
  obtain ⟨y,hy,he⟩ := hc.lineMap_mem (mem_image_of_mem e hz.2) (mem_image_of_mem e hp) z.1.property
  change AffineMap.lineMap (e z.2) (e p) (z.1 : ℝ) ∈ e.target
  rw [← he]
  exact e.map_source (hK hy)

variable [ChartedSpace (Model n) M]

/-- On any common overlap the two straight segments represent the same
motion. Convexity ensures the entire segment lies in the overlap. -/
private theorem slide_change (G : GoodCover n M) (i j : Fin G.m) {x p : M}
    (hxi : x ∈ G.U i) (hxj : x ∈ G.U j) (hpi : p ∈ G.U i) (hpj : p ∈ G.U j)
    (t : unitInterval) :
    slide (chartAt (Model n) (G.base i)) p (t,x) =
      slide (chartAt (Model n) (G.base j)) p (t,x) := by
  let e (k : Fin G.m) := chartAt (Model n) (G.base k)
  have hc : Convex ℝ (e i '' (G.U i ∩ G.U j)) := by
    have hu : (⋂ k ∈ ({i,j} : Finset _), G.U k) = G.U i ∩ G.U j := by simp
    rw [← hu]
    exact (G.chart_image_inter_U_convex_open _ i (by simp)).2.1
  obtain ⟨hm,he⟩ := slide_mem (e:=e i) (inter_subset_left.trans (G.U_subset_source i))
    hc ⟨hxi,hxj⟩ ⟨hpi,hpj⟩ t
  obtain ⟨a,ha⟩ := G.aff_transition i j
  have hj : e j (slide (e i) p (t,x)) = AffineMap.lineMap (e j x) (e j p) (t : ℝ) := by
    exact (ha _ hm).trans (by
      rw [he,a.apply_lineMap,← ha x ⟨hxi,hxj⟩,← ha p ⟨hpi,hpj⟩])
  change slide (e i) p (t,x) = (e j).symm (AffineMap.lineMap (e j x) (e j p) (t : ℝ))
  rw [← hj,(e j).left_inv (G.U_subset_source j hm.2)]

/-- Convex hulls of finitely many chosen face points give the compact
sets on which all the motions are uniformly continuous. -/
private theorem compact_pieces (G : GoodCover n M) (p : List (Fin G.m) → M)
    (hp : ∀ s ∈ nerve G.U univ, ∀ i ∈ s, p s ∈ G.U i) :
    ∃ K : Fin G.m → Set M, (∀ i, IsCompact (K i)) ∧ (∀ i, K i ⊆ G.U i) ∧
      (∀ i, Convex ℝ (chartAt (Model n) (G.base i) '' K i)) ∧
      ∀ s ∈ nerve G.U univ, ∀ i ∈ s, p s ∈ K i := by
  classical
  let e (i : Fin G.m) := chartAt (Model n) (G.base i)
  let L (i : Fin G.m) := (nerve G.U univ).filter (fun s => i ∈ s)
  let W (i : Fin G.m) := convexHull ℝ (e i '' (p '' (L i : Set (List (Fin G.m)))))
  have hu (i : Fin G.m) : W i ⊆ e i '' G.U i := by
    have hc : Convex ℝ (e i '' G.U i) := by
      simpa only [Finset.set_biInter_singleton] using
        (G.chart_image_inter_U_convex_open {i} i (by simp)).2.1
    apply convexHull_min _ hc
    apply image_mono
    rintro _ ⟨s,hs,rfl⟩
    exact hp s (Finset.mem_filter.mp hs).1 i (Finset.mem_filter.mp hs).2
  have ht (i : Fin G.m) : W i ⊆ (e i).target := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hu i hy
    exact (e i).map_source (G.U_subset_source i hx)
  let K (i : Fin G.m) := (e i).symm '' W i
  refine ⟨K,?_,?_,?_,?_⟩
  · intro i
    have hw : IsCompact (W i) :=
      (((L i).finite_toSet.image p).image (e i)).isCompact_convexHull ℝ
    exact hw.image_of_continuousOn ((e i).symm.continuousOn.mono (ht i))
  · intro i
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := hu i hy
    rwa [(e i).left_inv (G.U_subset_source i hx)]
  · intro i
    have he : e i '' K i = W i := by
      ext y
      constructor
      · rintro ⟨x,⟨z,hz,rfl⟩,rfl⟩
        rwa [(e i).right_inv (ht i hz)]
      · intro hy
        exact ⟨(e i).symm y,mem_image_of_mem _ hy,(e i).right_inv (ht i hy)⟩
    change Convex ℝ (e i '' K i)
    rw [he]
    exact convex_convexHull _ _
  · intro s hs i hi
    have h : s ∈ (L i : Set (List (Fin G.m))) := Finset.mem_filter.mpr ⟨hs,hi⟩
    exact ⟨e i (p s),subset_convexHull ℝ _ (mem_image_of_mem _ (mem_image_of_mem _ h)),
      (e i).left_inv (G.U_subset_source i (hp s hs i hi))⟩

/-- The compact hulls and interpolation on overlaps supply every input
to the controlled list-chain construction, also for the restricted nerve. -/
theorem exists_controlledLift [Nonempty M] (G : GoodCover n M) (Z : Set M)
    (S : AffineSubspace ℝ (Model n))
    (hf : ∀ p : M, (chartAt (Model n) p).IsImage Z (S : Set (Model n)))
    (ε : ℝ) (hε : 0 < ε) : ∃ J, ControlledLift G.U Z ε J := by
  classical
  have pick (s : List (Fin G.m)) : ∃ x : M,
      (s ∈ nerve G.U univ → ∀ i ∈ s, x ∈ G.U i) ∧ (s ∈ nerve G.U Z → s ≠ [] → x ∈ Z) := by
    by_cases hn : s = []
    · exact ⟨Classical.arbitrary M,by simp [hn]⟩
    by_cases hz : s ∈ nerve G.U Z
    · obtain ⟨x,hx,h⟩ := (mem_nerve.mp hz).2.resolve_left hn
      exact ⟨x,fun _ => h,fun _ _ => hx⟩
    by_cases hs : s ∈ nerve G.U univ
    · obtain ⟨x,_,h⟩ := (mem_nerve.mp hs).2.resolve_left hn
      exact ⟨x,fun _ => h,fun h' => (hz h').elim⟩
    exact ⟨Classical.arbitrary M,fun h => (hs h).elim,fun h => (hz h).elim⟩
  choose p hp hpZ using pick
  obtain ⟨K,hK,hKU,hconv,hpK⟩ := compact_pieces G p hp
  let e (i : Fin G.m) := chartAt (Model n) (G.base i)
  have he (i : Fin G.m) : K i ⊆ (e i).source := (hKU i).trans (G.U_subset_source i)
  let F (s : List (Fin G.m)) (z : unitInterval × M) :=
    if h : ∃ i ∈ s, z.2 ∈ K i then slide (e h.choose) (p s) z else z.2
  have eq (s : List (Fin G.m)) (hs : s ∈ nerve G.U univ) (i : Fin G.m) (hi : i ∈ s)
      (x : M) (hx : x ∈ K i) (t : unitInterval) : F s (t,x) = slide (e i) (p s) (t,x) := by
    have h : ∃ j ∈ s, x ∈ K j := ⟨i,hi,hx⟩
    simp only [F,dif_pos h]
    exact slide_change G h.choose i (hKU _ h.choose_spec.2) (hKU _ hx)
      (hp s hs _ h.choose_spec.1) (hp s hs i hi) t
  apply controlledLift_of_contractions G.U K Z hK hKU p hpK hpZ F _ _ _ _ _ ε hε
  · intro s hs i hi
    apply (slide_continuous (he i) (hconv i) (hpK s hs i hi)).congr
    exact fun z hz => eq s hs i hi z.2 hz.2 z.1
  · intro s hs x
    by_cases h : ∃ i ∈ s, x ∈ K i
    · obtain ⟨i,hi,hx⟩ := h
      rw [eq s hs i hi x hx]
      simp [slide,(e i).left_inv (he i hx)]
    · simp [F,h]
  · intro s hs i hi x hx
    rw [eq s hs i hi x hx]
    simp [slide,(e i).left_inv (he i (hpK s hs i hi))]
  · intro s hs i hi x hx t
    rw [eq s hs i hi x hx]
    exact (slide_mem (he i) (hconv i) hx (hpK s hs i hi) t).1
  · intro s hs i hi x hx hz t
    have hu := nerve_mono (subset_univ Z) hs
    have hpz := hpZ s hs (by intro h; simp [h] at hi)
    have hpi := hpK s hu i hi
    rw [eq s hu i hi x hx]
    obtain ⟨hm,heq⟩ := slide_mem (he i) (hconv i) hx hpi t
    apply (hf (G.base i) (he i hm)).mp
    rw [heq]
    exact S.convex.lineMap_mem ((hf (G.base i) (he i hx)).mpr hz)
      ((hf (G.base i) (he i hpi)).mpr hpz) t.property

/-- A relative collapse, through maps preserving the plane, identifies the
nerve weights of a sufficiently fine affine cover and its restriction. -/
theorem exists_equal_weight_cover [CompactSpace M] [Nonempty M] (Z : Set M)
    (S : AffineSubspace ℝ (Model n))
    (hf : ∀ p : M, (chartAt (Model n) p).IsImage Z (S : Set (Model n)))
    (haff : AffineTransitions n M)
    (F : unitInterval × M → M) (hF : Continuous F) (h0 : ∀ x, F (0,x) = x)
    (hZ : ∀ t x, x ∈ Z → F (t,x) ∈ Z)
    (hcollapse : ∀ x, F (1,x) = x → x ∈ interior ((fun y => F (1,y)) ⁻¹' Z)) :
    ∃ G : GoodCover n M, weight G.U univ = weight G.U Z := by
  have h1 : Continuous (fun y => F (1,y)) :=
    hF.comp (continuous_const.prodMk continuous_id)
  obtain ⟨δ,hδ,contact⟩ := exists_contact_radius h1 hcollapse
  obtain ⟨G,mesh⟩ := exists_fine_goodCover n M haff δ hδ
  exact ⟨G,weight_eq_of_motion G.U Z G.isOpen_U G.cover_U F hF h0 hZ
    (fun i x hx hy => contact x (mesh i x hx _ hy)) (exists_controlledLift G Z S hf)⟩

end ChernAffine.ListChain

end

-- H1ComponentCharts
section

-- The covering atlas below is adapted from DifferentialGeometry, Apache 2.0.
-- Copyright 2026 The DifferentialGeometry contributors. Revision afc0a69081be678c24cb55c5111236af329bfda1.

noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.Topology.Manifold

variable {E H M C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace C] {p : C → M} (hp : IsLocalHomeomorph p)


def coveringChart (x : C) : OpenPartialHomeomorph C H :=
  (hp.localInverseAt x).symm.trans (chartAt H (p x))


theorem coveringChart_apply (x y : C) : coveringChart (H := H) hp x y = chartAt H (p x) (p y) := by
  simp [coveringChart, OpenPartialHomeomorph.trans_apply]


theorem mem_coveringChart_source (x : C) : x ∈ (coveringChart (H := H) hp x).source := by
  simp [coveringChart]


theorem coveringChart_symm_projects (x : C) {y : H} (hy : y ∈ (coveringChart (H := H) hp x).target) :
    p ((coveringChart (H := H) hp x).symm y) = (chartAt H (p x)).symm y := by
  change p (hp.localInverseAt x ((chartAt H (p x)).symm y)) = _
  apply hp.apply_localInverseAt_of_mem
  exact hy.2


theorem coveringChart_transition_source (a b : C) :
    ((coveringChart (H := H) hp a).symm.trans (coveringChart (H := H) hp b)).source ⊆
      ((chartAt H (p a)).symm.trans (chartAt H (p b))).source := by
  intro y hy
  have ha : y ∈ (coveringChart (H := H) hp a).target := hy.1
  have hb : p ((coveringChart (H := H) hp a).symm y) ∈ (chartAt H (p b)).source := by
    have h := hy.2.2
    simpa only [OpenPartialHomeomorph.symm_symm, IsLocalHomeomorph.localInverseAt_symm, Set.mem_preimage] using h
  refine ⟨ha.1, ?_⟩
  change (chartAt H (p a)).symm y ∈ (chartAt H (p b)).source
  rw [← coveringChart_symm_projects (H := H) hp a ha]
  exact hb


theorem coveringChart_transition_eqOn (a b : C) :
    EqOn ((chartAt H (p a)).symm.trans (chartAt H (p b)))
      ((coveringChart (H := H) hp a).symm.trans (coveringChart (H := H) hp b))
      ((coveringChart (H := H) hp a).symm.trans (coveringChart (H := H) hp b)).source := by
  intro y hy
  change chartAt H (p b) ((chartAt H (p a)).symm y) =
    coveringChart (H := H) hp b ((coveringChart (H := H) hp a).symm y)
  rw [coveringChart_apply, coveringChart_symm_projects (H := H) hp a hy.1]


abbrev coveringChartedSpace : ChartedSpace H C where
  atlas := range (coveringChart (H := H) hp)
  chartAt := coveringChart (H := H) hp
  mem_chart_source := mem_coveringChart_source (H := H) hp
  chart_mem_atlas x := mem_range_self x

end DifferentialGeometry.Topology.Manifold
end

section

open OMA.S_wp_chern_s_conjecture_affine_geometry
open DifferentialGeometry.Topology.Manifold
open Set Bundle
open scoped Manifold ContDiff Topology

namespace ChernAffine.Covering

variable {d : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Model (d+1)) Y]
/-- The lifted charts on a local homeomorphism satisfy the precise affine
transition requirement whenever the original preferred charts do. -/
theorem affineTransitions_coveringCharts {X : Type} [TopologicalSpace X] (p : X → Y)
    (hp : IsLocalHomeomorph p) (ha : AffineTransitions (d+1) Y) :
    letI := coveringChartedSpace (H := Model (d+1)) hp
    AffineTransitions (d+1) X := by
  let _ := coveringChartedSpace (H := Model (d+1)) hp
  intro a b e x hx
  have hbase := coveringChart_transition_source (H := Model (d+1)) hp a b hx
  obtain ⟨U,ho,hxU,_,g,hg⟩ := ha (p a) (p b) x hbase
  refine ⟨U ∩ e.source,ho.inter e.open_source,⟨hxU,hx⟩,inter_subset_right,g,?_⟩
  intro y hy
  exact ((coveringChart_transition_eqOn (H := Model (d+1)) hp a b) hy.2).symm.trans (hg hy.1)
end ChernAffine.Covering

end

section

open Set Filter Topology Bundle
open scoped Manifold ContDiff
open OMA.S_wp_chern_s_conjecture_affine_geometry

namespace ChernAffine.ConvexDisplacement

variable {n : ℕ} {M : Type} [TopologicalSpace M] [charts : ChartedSpace (Model n) M]

/-- Local affine coordinate changes carry each prescribed set of points into
the set for the receiving chart. The sets can extend beyond chart targets. -/
def PointSetTransitions (A : M → Set (Model n)) : Prop :=
  ∀ p q : M,
    let e := (chartAt (Model n) p).symm.trans (chartAt (Model n) q)
    ∀ x ∈ e.source, ∃ U : Set (Model n), IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧
      ∃ a : Model n ≃ᵃ[ℝ] Model n, EqOn e a U ∧ MapsTo a (A p) (A q)


end ChernAffine.ConvexDisplacement
end

section

open Set Topology
open OMA.S_wp_chern_s_conjecture_affine_geometry

namespace ChernAffine.InvariantPlaneCharts

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private noncomputable def forward (e : OpenPartialHomeomorph X Y) {S : Set X} {T : Set Y}
    (h : e.IsImage S T) (y₀ : T) (x : S) : T := by
  classical
  exact if hx : x.val ∈ e.source then ⟨e x.val, (h hx).mpr x.property⟩ else y₀

private theorem forward_val (e : OpenPartialHomeomorph X Y) {S : Set X} {T : Set Y}
    (h : e.IsImage S T) (y₀ : T) {x : S} (hx : x.val ∈ e.source) :
    (forward e h y₀ x).val = e x.val := by simp [forward, hx]

private theorem continuousOn_forward (e : OpenPartialHomeomorph X Y) {S : Set X} {T : Set Y}
    (h : e.IsImage S T) (y₀ : T) :
    ContinuousOn (forward e h y₀) (Subtype.val ⁻¹' e.source) := by
  apply IsInducing.subtypeVal.continuousOn_iff.mpr
  exact (e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hx => hx)).congr
    (fun _ hx => forward_val e h y₀ hx)

/-- Restrict a chart to two corresponding subspaces; the subsets themselves
need not be open. Its source and target are open in the subtype topologies. -/
noncomputable def restricted (e : OpenPartialHomeomorph X Y) {S : Set X} {T : Set Y}
    (h : e.IsImage S T) (x₀ : S) (y₀ : T) : OpenPartialHomeomorph S T where
  toFun := forward e h y₀
  invFun := forward e.symm h.symm x₀
  source := Subtype.val ⁻¹' e.source
  target := Subtype.val ⁻¹' e.target
  map_source' _ hx := by change (forward e h y₀ _).val ∈ e.target; rw [forward_val e h y₀ hx]; exact e.map_source hx
  map_target' _ hy := by change (forward e.symm h.symm x₀ _).val ∈ e.source; rw [forward_val e.symm h.symm x₀ hy]; exact e.map_target hy
  left_inv' x hx := by
    apply Subtype.ext
    have hv := forward_val e h y₀ (x := x) hx
    rw [forward_val e.symm h.symm x₀ (hv ▸ e.map_source hx), hv, e.left_inv hx]
  right_inv' y hy := by
    apply Subtype.ext
    have hv := forward_val e.symm h.symm x₀ (x := y) hy
    rw [forward_val e h y₀ (hv ▸ e.map_target hy), hv, e.right_inv hy]
  open_source := e.open_source.preimage continuous_subtype_val
  open_target := e.open_target.preimage continuous_subtype_val
  continuousOn_toFun := continuousOn_forward e h y₀
  continuousOn_invFun := continuousOn_forward e.symm h.symm x₀

theorem restricted_apply (e : OpenPartialHomeomorph X Y) {S : Set X} {T : Set Y}
    (h : e.IsImage S T) (x₀ : S) (y₀ : T) {x : S} (hx : x.val ∈ e.source) :
    (restricted e h x₀ y₀ x).val = e x.val := forward_val e h y₀ hx

theorem restricted_symm_apply (e : OpenPartialHomeomorph X Y) {S : Set X} {T : Set Y}
    (h : e.IsImage S T) (x₀ : S) (y₀ : T) {y : T} (hy : y.val ∈ e.target) :
    ((restricted e h x₀ y₀).symm y).val = e.symm y.val := forward_val e.symm h.symm x₀ hy

variable {n k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model n) M]

/-- The locus where the base point of the preferred chart lies in the prescribed set. -/
def locus (A : M → Set (Model n)) : Set M := {x | chartAt (Model n) x x ∈ A x}

private theorem mem_change {A : M → Set (Model n)} (h : ConvexDisplacement.PointSetTransitions A)
    {p q z : M} (hp : z ∈ (chartAt (Model n) p).source) (hq : z ∈ (chartAt (Model n) q).source)
    (hz : chartAt (Model n) p z ∈ A p) : chartAt (Model n) q z ∈ A q := by
  have hs : chartAt (Model n) p z ∈ ((chartAt (Model n) p).symm.trans (chartAt (Model n) q)).source := by
    change _ ∈ (chartAt (Model n) p).target ∩ _
    exact ⟨(chartAt (Model n) p).map_source hp, by simpa [(chartAt (Model n) p).left_inv hp] using hq⟩
  obtain ⟨_,_,hU,_,a,he,hm⟩ := h p q _ hs
  have ha := he hU
  change chartAt (Model n) q ((chartAt (Model n) p).symm (chartAt (Model n) p z)) = _ at ha
  rw [(chartAt (Model n) p).left_inv hp] at ha
  exact ha ▸ hm hz

/-- Point-set preservation on chart transitions gives the exact image of the
locus in every chart. Applying the hypothesis in both directions gives equality. -/
theorem isImage_locus {A : M → Set (Model n)} (h : ConvexDisplacement.PointSetTransitions A)
    (p : M) : (chartAt (Model n) p).IsImage (locus A) (A p) :=
  fun {z} hz => ⟨mem_change h hz (mem_chart_source _ z), mem_change h (mem_chart_source _ z) hz⟩

/-- A family of relatively closed model sets cutting out the same locus in
every chart gives a closed subset of the base. -/
theorem isClosed_locus {A : M → Set (Model n)}
    (h : ∀ p, (chartAt (Model n) p).IsImage (locus A) (A p))
    (hA : ∀ p, IsClosed (A p)) : IsClosed (locus A) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hs := mem_chart_source (Model n) x
  have hn := (chartAt (Model n) x).continuousAt hs
    ((hA x).isOpen_compl.mem_nhds (show chartAt (Model n) x x ∈ (A x)ᶜ from hx))
  filter_upwards [(chartAt (Model n) x).open_source.mem_nhds hs, hn] with y hy hya
  exact fun hyl => hya ((h x hy).mpr hyl)

/-- The restricted preferred chart, in a chosen model for the set in its target. -/
noncomputable def locusChart {A : M → Set (Model n)}
    (h : ∀ p, (chartAt (Model n) p).IsImage (locus A) (A p))
    (E : ∀ p, A p ≃ₜ Model k) (p : locus A) : OpenPartialHomeomorph (locus A) (Model k) :=
  (restricted (chartAt (Model n) p.val) (h p.val) p
    ⟨chartAt (Model n) p.val p.val, p.property⟩).transHomeomorph (E p.val)

theorem locusChart_source {A : M → Set (Model n)}
    (h : ∀ p, (chartAt (Model n) p).IsImage (locus A) (A p))
    (E : ∀ p, A p ≃ₜ Model k) (p : locus A) :
    (locusChart h E p).source = Subtype.val ⁻¹' (chartAt (Model n) p.val).source := rfl

theorem locusChart_target {A : M → Set (Model n)}
    (h : ∀ p, (chartAt (Model n) p).IsImage (locus A) (A p))
    (E : ∀ p, A p ≃ₜ Model k) (p : locus A) :
    (locusChart h E p).target = (fun t => ((E p.val).symm t).val) ⁻¹'
      (chartAt (Model n) p.val).target := rfl

theorem locusChart_apply {A : M → Set (Model n)}
    (h : ∀ p, (chartAt (Model n) p).IsImage (locus A) (A p))
    (E : ∀ p, A p ≃ₜ Model k) (p z : locus A) (hz : z.val ∈ (chartAt (Model n) p.val).source) :
    ((E p.val).symm (locusChart h E p z)).val = chartAt (Model n) p.val z.val := by
  change ((E p.val).symm (E p.val _)).val = _
  rw [Homeomorph.symm_apply_apply]
  exact restricted_apply _ (h p.val) p ⟨_,p.property⟩ hz

theorem locusChart_symm_apply {A : M → Set (Model n)}
    (h : ∀ p, (chartAt (Model n) p).IsImage (locus A) (A p))
    (E : ∀ p, A p ≃ₜ Model k) (p : locus A) {t : Model k} (ht : t ∈ (locusChart h E p).target) :
    ((locusChart h E p).symm t).val = (chartAt (Model n) p.val).symm ((E p.val).symm t).val :=
  restricted_symm_apply _ (h p.val) p ⟨_,p.property⟩ ht

/-- These actual restrictions form an atlas on the subtype, including when
the locus has several connected components or is empty. -/
noncomputable abbrev locusCharts {A : M → Set (Model n)}
    (h : ∀ p, (chartAt (Model n) p).IsImage (locus A) (A p))
    (E : ∀ p, A p ≃ₜ Model k) : ChartedSpace (Model k) (locus A) where
  atlas := range (locusChart h E)
  chartAt := locusChart h E
  mem_chart_source p := mem_chart_source (Model n) p.val
  chart_mem_atlas p := mem_range_self p

variable {A : M → AffineSubspace ℝ (Model n)}

/-- Every compatible family of affine planes has closed incidence locus. -/
theorem isClosed_planeLocus (h : ConvexDisplacement.PointSetTransitions (fun p => (A p : Set (Model n)))) :
    IsClosed (locus (fun p => (A p : Set (Model n)))) :=
  isClosed_locus (isImage_locus h) (fun p => (A p).closed_of_finiteDimensional)

private noncomputable def affineRestriction {P Q : AffineSubspace ℝ (Model n)}
    [Nonempty P] [Nonempty Q] (a : Model n ≃ᵃ[ℝ] Model n) (ha : MapsTo a P Q)
    (u : P ≃ᵃ[ℝ] Model k) (v : Q ≃ᵃ[ℝ] Model k) : Model k ≃ᵃ[ℝ] Model k := by
  have hl : P.map a.toAffineMap ≤ Q := by
    rintro z ⟨x,hx,rfl⟩
    exact ha hx
  let g := a.toAffineMap.restrict hl
  let f := v.toAffineMap.comp (g.comp u.symm.toAffineMap)
  have hi : Function.Injective f :=
    v.injective.comp ((AffineMap.restrict.injective a.injective hl).comp u.symm.injective)
  exact AffineEquiv.ofBijective (φ := f) ⟨hi, f.linear_surjective_iff.mp
    (LinearMap.surjective_of_injective (f.linear_injective_iff.mpr hi))⟩

/-- The lower-dimensional atlas uses the original affine transitions
restricted to the invariant planes, in arbitrary affine coordinates there. -/
theorem affineTransitions_locus [∀ p, Nonempty (A p)]
    (h : ConvexDisplacement.PointSetTransitions (fun p => (A p : Set (Model n))))
    (B : ∀ p, A p ≃ᵃ[ℝ] Model k) :
    letI := locusCharts (isImage_locus h) (fun p => (B p).toContinuousAffineEquiv.toHomeomorph)
    AffineTransitions k (locus (fun p => (A p : Set (Model n)))) := by
  let E (p : M) := (B p).toContinuousAffineEquiv.toHomeomorph
  let C := locusChart (isImage_locus h) E
  intro p q e x hx
  let tr := (chartAt (Model n) p.val).symm.trans (chartAt (Model n) q.val)
  let lift (u : Model k) : Model n := ((E p.val).symm u).val
  have hlift : Continuous lift := continuous_subtype_val.comp (E p.val).symm.continuous
  have image_mem {u : Model k} (hu : u ∈ e.source) : lift u ∈ tr.source := by
    change u ∈ (C p).target ∩ (C p).symm ⁻¹' (C q).source at hu
    change lift u ∈ (chartAt (Model n) p.val).target ∩ _
    refine ⟨hu.1, ?_⟩
    have hv := locusChart_symm_apply (isImage_locus h) E p hu.1
    change (chartAt (Model n) p.val).symm ((E p.val).symm u).val ∈ (chartAt (Model n) q.val).source
    rw [← hv]
    exact hu.2
  obtain ⟨U, hU, hxu, _, a, he, hm⟩ := h p.val q.val _ (image_mem hx)
  let b := affineRestriction a hm (B p.val) (B q.val)
  refine ⟨e.source ∩ lift ⁻¹' U, e.open_source.inter (hU.preimage hlift),
    ⟨hx,hxu⟩, inter_subset_left, b, ?_⟩
  intro t ht
  obtain ⟨hte,htU⟩ := ht
  change t ∈ (C p).target ∩ (C p).symm ⁻¹' (C q).source at hte
  apply (E q.val).symm.injective
  apply Subtype.ext
  have hf := locusChart_apply (isImage_locus h) E q ((C p).symm t) hte.2
  have hg := locusChart_symm_apply (isImage_locus h) E p hte.1
  change ((E q.val).symm (C q ((C p).symm t))).val = _
  rw [hf, hg]
  have ha := he htU
  let w : A q.val := ⟨a (lift t), hm ((E p.val).symm t).property⟩
  change _ = ((B q.val).symm (B q.val w)).val
  rw [AffineEquiv.symm_apply_apply]
  exact ha

/-- Fixed finite dimension alone supplies the choices of affine coordinates
on the planes and an atlas with the project's affine transitions. -/
theorem exists_affine_locusCharts [∀ p, Nonempty (A p)]
    (h : ConvexDisplacement.PointSetTransitions (fun p => (A p : Set (Model n))))
    (hd : ∀ p, Module.finrank ℝ (A p).direction = k) :
    ∃ C : ChartedSpace (Model k) (locus (fun p => (A p : Set (Model n)))), @AffineTransitions k (locus (fun p => (A p : Set (Model n)))) _ C := by
  let e (p : M) : (A p).direction ≃ₗ[ℝ] Model k :=
    LinearEquiv.ofFinrankEq _ _ (by simpa [Model] using hd p)
  let B (p : M) : A p ≃ᵃ[ℝ] Model k :=
    (AffineEquiv.vaddConst ℝ (Classical.choice (inferInstance : Nonempty (A p)))).symm.trans
      (e p).toAffineEquiv
  exact ⟨_, affineTransitions_locus h B⟩
end ChernAffine.InvariantPlaneCharts

end
namespace ChernAffine.ShortPlane
open OMA.S_wp_chern_s_conjecture_affine_geometry ListChain Set

private theorem component_inter {Z : Type} [TopologicalSpace Z] {ι : Type}
    (U : ι → Set Z) (I : Finset ι) (V : Set Z)
    (hs : (⋂ i ∈ I, U i) ⊆ V) (hc : ContractibleSpace (⋂ i ∈ I, U i)) :
    ContractibleSpace (⋂ i ∈ I, (Subtype.val : V → Z) ⁻¹' U i) := by
  let e : (⋂ i ∈ I, (Subtype.val : V → Z) ⁻¹' U i) ≃ₜ (⋂ i ∈ I, U i) :=
    { toFun := fun x => ⟨x.1.1, mem_iInter₂.mpr fun i hi => mem_iInter₂.mp x.2 i hi⟩
      invFun := fun x => ⟨⟨x.1,hs x.2⟩, mem_iInter₂.mpr fun i hi => mem_iInter₂.mp x.2 i hi⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact e.contractibleSpace

/-- Take the actual fibers of the connected-component quotient, with their
subspace topology, and compute the truncated Euler characteristic. -/
theorem component_data {k : ℕ} {Z : Type} [TopologicalSpace Z]
    [T2Space Z] [SecondCountableTopology Z] [CompactSpace Z] [ChartedSpace (Model (k+1)) Z] (ha : AffineTransitions (k+1) Z) :
    let N := fun c : ConnectedComponents Z => {z : Z // ConnectedComponents.mk z = c}
    ∃ (_ : Fintype (ConnectedComponents Z)) (charts : ∀ c, ChartedSpace (Model (k+1)) (N c)),
      (∀ c, CompactSpace (N c) ∧ ConnectedSpace (N c) ∧
        @AffineTransitions (k+1) (N c) _ (charts c)) ∧
      eulerCharacteristic (k+1) Z = ∑ c, eulerCharacteristic (k+1) (N c) := by
  classical
  let _ : LocallyPathConnectedSpace Z := ChartedSpace.locallyPathConnectedSpace (Model (k+1)) Z
  let _ : Fintype (ConnectedComponents Z) := Fintype.ofFinite _
  let q := ConnectedComponents.mk (α := Z)
  let F (c : ConnectedComponents Z) := {z : Z | q z = c}
  have hset (z : Z) : F (q z) = connectedComponent z := connectedComponents_preimage_singleton
  have hopen (c : ConnectedComponents Z) : IsOpen (F c) := by
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [hset z]
    exact isOpen_connectedComponent
  have hi (c : ConnectedComponents Z) : IsLocalHomeomorph (Subtype.val : F c → Z) :=
    (hopen c).isOpenEmbedding_subtypeVal.isLocalHomeomorph
  let charts (c : ConnectedComponents Z) : ChartedSpace (Model (k+1)) (F c) :=
    DifferentialGeometry.Topology.Manifold.coveringChartedSpace (H := Model (k+1)) (hi c)
  have H (c : ConnectedComponents Z) : CompactSpace (F c) ∧ ConnectedSpace (F c) ∧
      @AffineTransitions (k+1) (F c) _ (charts c) := by
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    refine ⟨?_, ?_, Covering.affineTransitions_coveringCharts _ (hi (q z)) ha⟩
    · change CompactSpace (F (q z))
      rw [hset z]
      exact isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
    · change ConnectedSpace (F (q z))
      rw [hset z]
      exact isConnected_iff_connectedSpace.mp isConnected_connectedComponent

  refine ⟨inferInstance, charts, H, ?_⟩
  obtain ⟨G⟩ := ChernOdd.exists_goodCover (k+1) Z ha
  have within (I : Finset (Fin G.m)) (hI : I.Nonempty) (x : Z)
      (hx : x ∈ ⋂ i ∈ I, G.U i) : (⋂ i ∈ I, G.U i) ⊆ F (q x) := by
    rw [hset x]
    have := G.inter_U_contractible I hI ⟨x,hx⟩
    exact (isConnected_iff_connectedSpace.mpr (inferInstance : ConnectedSpace (⋂ i ∈ I, G.U i))).subset_connectedComponent hx
  rw [eulerCharacteristic_eq_affineCover_weight (Nat.succ_pos k) ha G]
  refine (weight_components G.U univ F (fun _ => subset_univ _) ?_).trans ?_
  · rintro I hI ⟨x,_,hx⟩
    refine ⟨q x,⟨x,rfl,hx⟩,?_⟩
    rintro c ⟨y,hy,hyI⟩
    exact (show q y = c from hy).symm.trans (within I hI x hx hyI)
  · apply Finset.sum_congr rfl
    intro c _
    let _ := (H c).1
    let _ := charts c
    let inc : F c → Z := Subtype.val
    have hr : Set.range inc = F c := Subtype.range_val
    refine (weight_preimage G.U (F c) inc hr).trans (eulerCharacteristic_eq_weight
      (Nat.succ_pos k) (H c).2.2 (fun i => inc ⁻¹' G.U i)
      (fun i => (G.isOpen_U i).preimage continuous_subtype_val)
      (fun x => G.cover_U x.val) ?_).symm
    rintro I hI ⟨x,hx⟩
    have hx' : x.val ∈ ⋂ i ∈ I, G.U i := mem_iInter₂.mpr fun i hi => mem_iInter₂.mp hx i hi
    have hs := within I hI x.val hx'
    rw [show q x.val = c from x.property] at hs
    exact component_inter G.U I (F c) hs (G.inter_U_contractible I hI ⟨_,hx'⟩)

end ChernAffine.ShortPlane

end

-- H1NerveReduction
section

namespace ChernAffine.ShortPlane
open OMA.S_wp_chern_s_conjecture_affine_geometry ListChain Set ChernOdd

theorem good_on_locus {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Model n) M] (G : GoodCover n M) (Z : Set M)
    (S : AffineSubspace ℝ (Model n))
    (hf : ∀ p : M, (chartAt (Model n) p).IsImage Z (S : Set (Model n)))
    (I : Finset (Fin G.m)) (hI : I.Nonempty)
    (hne : (⋂ i ∈ I, (Subtype.val : Z → M) ⁻¹' G.U i).Nonempty) :
    ContractibleSpace (⋂ i ∈ I, (Subtype.val : Z → M) ⁻¹' G.U i) := by
  obtain ⟨j,hj⟩ := hI
  let V := ⋂ i ∈ I, G.U i
  let e := chartAt (Model n) (G.base j)
  have he : V ⊆ e.source := (biInter_subset_of_mem hj).trans (G.U_subset_source j)
  have heq : e '' (Z ∩ V) = (S : Set (Model n)) ∩ (e '' V) := by
    ext y
    constructor
    · rintro ⟨x,⟨hx,hv⟩,rfl⟩
      exact ⟨(hf (G.base j) (he hv)).mpr hx,x,hv,rfl⟩
    · rintro ⟨hs,x,hv,rfl⟩
      exact ⟨x,⟨(hf (G.base j) (he hv)).mp hs,hv⟩,rfl⟩
  let h : (⋂ i ∈ I, (Subtype.val : Z → M) ⁻¹' G.U i) ≃ₜ (Z ∩ V : Set M) :=
    { toFun := fun x => ⟨x.1.1,x.1.2,mem_iInter₂.mpr fun i hi => mem_iInter₂.mp x.2 i hi⟩
      invFun := fun x => ⟨⟨x.1,x.2.1⟩,mem_iInter₂.mpr fun i hi => mem_iInter₂.mp x.2.2 i hi⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have ne : (Z ∩ V).Nonempty := ⟨(h hne.to_subtype.some).1,(h hne.to_subtype.some).2⟩
  have hc : Convex ℝ (e '' (Z ∩ V)) := by
    rw [heq]
    exact S.convex.inter (G.chart_image_inter_U_convex_open I j hj).2.1
  let _ := _K hc (ne.image e)
  exact (h.trans (e.homeomorphOfImageSubsetSource (inter_subset_right.trans he) rfl)).contractibleSpace

/-- Only the relative nerve calculation is needed for the single-file alternative. -/
def RelativeNerve : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Model n) M],
    AffineTransitions n M → ∀ S : AffineSubspace ℝ (Model n), (S : Set (Model n)).Nonempty →
    ConvexDisplacement.PointSetTransitions (M := M) (fun _ => (S : Set (Model n))) →
    ∀ Z : Set M, IsClosed Z → (∀ p : M, (chartAt (Model n) p).IsImage Z (S : Set (Model n))) →
      ∃ G : GoodCover n M, weight G.U univ = weight G.U Z

theorem h1_of_relative (hc : RelativeNerve) : OMA.R_wp_chern_s_conjecture_affine_geometry_R1.H1 := by
  intro n M top haus countable compact conn charts S
  dsimp only
  intro hk hkn hatlas
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hs : (S : Set (Model (d+1))).Nonempty := S.nonempty_iff_ne_bot.mpr (by
    intro hbot
    have hdir : S.direction = ⊥ :=
      hbot ▸ AffineSubspace.direction_bot ℝ (Model (d+1)) (Model (d+1))
    have hz : Module.finrank ℝ S.direction = 0 := by
      rw [hdir]
      simp
    exact hk.ne' hz)
  let A : M → AffineSubspace ℝ (Model (d+1)) := fun _ => S
  let sets := fun p : M => (A p : Set (Model (d+1)))
  let instNonemptyA : ∀ p : M, Nonempty (A p) := fun _ => hs.to_subtype
  have ht : ConvexDisplacement.PointSetTransitions sets := by
    intro p q e x hx
    obtain ⟨U, hU, hxU, hUe, a, hea, hS⟩ := hatlas p q x hx
    refine ⟨U, hU, hxU, hUe, a, hea, ?_⟩
    exact Set.mapsTo_iff_image_subset.mpr hS.subset
  have hd (p : M) : Module.finrank ℝ (A p).direction = r+1 := hr
  let Z := InvariantPlaneCharts.locus sets
  let _ : CompactSpace Z := isCompact_iff_compactSpace.mp (InvariantPlaneCharts.isClosed_planeLocus ht).isCompact
  obtain ⟨C, hC⟩ := @InvariantPlaneCharts.exists_affine_locusCharts _ _ M _ _ A instNonemptyA ht hd
  let _ : ChartedSpace (Model (r+1)) Z := C
  obtain ⟨fin, components, properties, total⟩ := component_data hC
  rw [hr]
  have ha : AffineTransitions (d+1) M := by
    intro p q e x hx
    obtain ⟨U,hu,hxU,hsu,a,he,_⟩ := hatlas p q x hx
    exact ⟨U,hu,hxU,hsu,a,he⟩
  have hiz : ∀ p : M, (chartAt (Model (d+1)) p).IsImage Z (S : Set (Model (d+1))) :=
    InvariantPlaneCharts.isImage_locus ht
  obtain ⟨G,he⟩ := hc (d+1) M ha S hs ht Z (InvariantPlaneCharts.isClosed_planeLocus ht) hiz
  let inc : Z → M := Subtype.val
  have eh := eulerCharacteristic_eq_weight (Nat.succ_pos r) hC (fun i => inc ⁻¹' G.U i)
    (fun i => (G.isOpen_U i).preimage continuous_subtype_val)
    (fun x => G.cover_U x.val) (good_on_locus G Z S hiz)
  refine ⟨fin,components,properties,?_⟩
  exact (eulerCharacteristic_eq_affineCover_weight (Nat.succ_pos d) ha G).trans
    (he.trans ((weight_preimage G.U Z inc Subtype.range_val).trans (eh.symm.trans total)))

end ChernAffine.ShortPlane

end

-- H1LocalRate
section

namespace ChernAffine.ShortPlane
open Set Filter Topology OMA.S_wp_chern_s_conjecture_affine_geometry ChernOdd

/-- Select a positive step on K and a full step around its intersection with Z. -/
theorem localRate {X : Type} [MetricSpace X] [CompactSpace X]
    (K U Z : Set X) (hK : IsCompact K) (hZ : IsClosed Z)
    (W : Set (X × ℝ)) (hW : IsOpen W) (hU : ∀ x t, (x,t) ∈ W → x ∈ U)
    (h0 : ∀ x ∈ K, (x,0) ∈ W) (h1 : ∀ x ∈ K ∩ Z, ∀ t ∈ Icc (0:ℝ) 1, (x,t) ∈ W) :
    ∃ r : X → ℝ, Continuous r ∧ (∀ x, r x ∈ Icc (0:ℝ) 1) ∧
      (∀ x ∈ K, 0 < r x) ∧ (∀ x ∈ K ∩ Z, ∀ᶠ y in 𝓝 x, r y = 1) ∧
      (∀ x ∉ U, ∀ᶠ y in 𝓝 x, r y = 0) ∧
      ∀ x, r x ≠ 0 → ∀ t ∈ Icc (0:ℝ) 1, (x,t*r x) ∈ W := by
  obtain ⟨A,B,hA,hB,hKA,h0B,hAB⟩ :=
    generalized_tube_lemma hK (isCompact_singleton (x := (0:ℝ))) hW (by
      rintro ⟨x,t⟩ ⟨hx,ht⟩
      obtain rfl : t = 0 := ht
      exact h0 x hx)
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp hB 0 (h0B (mem_singleton _))
  let a := min (δ/2) 1
  have ha : 0 < a := lt_min (by linarith) zero_lt_one
  have hal : a ≤ 1 := min_le_right _ _
  have haB : Icc (0:ℝ) a ⊆ B := by
    intro t ht
    apply hd
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (ht.2.trans (min_le_left _ _)) (half_lt_self hδ)
  obtain ⟨C,D,hC,_,hKC,hD,hCD⟩ :=
    generalized_tube_lemma (hK.inter_right hZ) (isCompact_Icc (a := (0:ℝ)) (b := 1)) hW
      (fun p hp => h1 p.1 hp.1 p.2 hp.2)
  obtain ⟨f,hf,_,hfs,hfb⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hA hKA
  obtain ⟨L,hL,hKL,hLC,hLc⟩ := exists_open_between_and_isCompact_closure (hK.inter_right hZ) hC hKC
  obtain ⟨g,hg,_,hgs,hgb⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hLc hC hLC
  let r (x : X) := max (a*f x) (g x)
  have haf (x : X) : a*f x ≤ a := mul_le_of_le_one_right ha.le (hfb x).2
  have hb (x : X) : r x ∈ Icc (0:ℝ) 1 :=
    ⟨(hgb x).1.trans (le_max_right _ _),max_le ((haf x).trans hal) (hgb x).2⟩
  refine ⟨r,by unfold r; fun_prop,hb,?_,?_,?_,?_⟩
  · intro x hx
    have hfx : f x = 1 := hf hx
    exact lt_of_lt_of_le (mul_pos ha (show 0 < f x by rw [hfx]; exact zero_lt_one)) (le_max_left _ _)
  · intro x hx
    filter_upwards [hL.mem_nhds (hKL hx)] with y hy
    exact le_antisymm (hb y).2 ((show 1 ≤ g y from (show g y = 1 from hg (subset_closure hy)).ge).trans (le_max_right _ _))
  · intro x hx
    have nx : x ∉ tsupport f := fun h =>
      hx (hU x 0 (hAB ⟨hfs h,h0B (mem_singleton _)⟩))
    have ny : x ∉ tsupport g := fun h =>
      hx (hU x 0 (hCD ⟨hgs h,hD ⟨le_rfl,zero_le_one⟩⟩))
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds nx,
      (isClosed_tsupport g).isOpen_compl.mem_nhds ny] with y hy hz
    simp [r,image_eq_zero_of_notMem_tsupport hy,image_eq_zero_of_notMem_tsupport hz]
  · intro x hx t ht
    have htx : t*r x ≤ r x := mul_le_of_le_one_left (hb x).1 ht.2
    have ht0 := mul_nonneg ht.1 (hb x).1
    by_cases h : x ∈ tsupport g
    · exact hCD ⟨hgs h,hD ⟨ht0,htx.trans (hb x).2⟩⟩
    have hg0 := image_eq_zero_of_notMem_tsupport h
    have hf' : x ∈ tsupport f := by
      by_contra hn
      exact hx (by simp [r,hg0,image_eq_zero_of_notMem_tsupport hn])
    exact hAB ⟨hfs hf',haB ⟨ht0,htx.trans (max_le (haf x) (by rw [hg0]; exact ha.le))⟩⟩

end ChernAffine.ShortPlane

end

-- H1Normal
section

namespace ChernAffine.ShortPlane
open Set Filter Topology OMA.S_wp_chern_s_conjecture_affine_geometry ChernOdd

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model n) M]
    (G : GoodCover n M) (S : AffineSubspace ℝ (Model n))

/-- The single affine map on a nonempty overlap preserves the marked plane. -/
theorem adapted (ht : ConvexDisplacement.PointSetTransitions (M := M) (fun _ => (S : Set (Model n))))
    (i j : Fin G.m) {x : M} (hxi : x ∈ G.U i) (hxj : x ∈ G.U j) :
    ∃ a : Model n ≃ᵃ[ℝ] Model n, MapsTo a S S ∧
      ∀ z ∈ G.U i ∩ G.U j, chartAt (Model n) (G.base j) z = a (chartAt (Model n) (G.base i) z) := by
  let e := chartAt (Model n) (G.base i)
  let f := chartAt (Model n) (G.base j)
  have he := G.U_subset_source i hxi
  have hf := G.U_subset_source j hxj
  have hm : e x ∈ (e.symm.trans f).source := by
    refine ⟨e.map_source he,?_⟩
    change e.symm (e x) ∈ f.source
    rwa [e.left_inv he]
  obtain ⟨V,hV,hxV,_,b,hb,hbS⟩ := ht (G.base i) (G.base j) (e x) hm
  obtain ⟨a,ha⟩ := G.aff_transition i j
  refine ⟨a,?_,ha⟩
  let W := e '' (G.U i ∩ G.U j)
  have hw : IsOpen W := e.isOpen_image_of_subset_source
    ((G.isOpen_U i).inter (G.isOpen_U j)) (inter_subset_left.trans (G.U_subset_source i))
  have eq : a.toAffineMap = b.toAffineMap := by
    apply AffineMap.ext_on ((hw.inter hV).affineSpan_eq_top ⟨e x,⟨x,⟨hxi,hxj⟩,rfl⟩,hxV⟩)
    rintro _ ⟨⟨y,hy,rfl⟩,hV'⟩
    have h := hb hV'
    change f (e.symm (e y)) = b (e y) at h
    rw [e.left_inv (G.U_subset_source i hy.1)] at h
    exact (ha y hy).symm.trans h
  change MapsTo a.toAffineMap S S
  rw [eq]
  exact hbS

noncomputable def normal (o : S) (x : Model n) : Model n ⧸ S.direction :=
  S.direction.mkQ (x - o.val)

theorem normal_zero (o : S) (x : Model n) : normal S o x = 0 ↔ x ∈ S := by
  unfold normal
  change (Submodule.Quotient.mk (x - o.val) : Model n ⧸ S.direction) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  exact AffineSubspace.vsub_right_mem_direction_iff_mem o.property x

theorem normal_line (o : S) (x p : Model n) (hp : p ∈ S) (s : ℝ) :
    normal S o (AffineMap.lineMap x p s) = (1-s) • normal S o x := by
  have he : AffineMap.lineMap x p s - o.val = (1-s) • (x-o.val) + s • (p-o.val) := by
    rw [AffineMap.lineMap_apply_module]
    module
  have h := (normal_zero S o p).mpr hp
  unfold normal at *
  rw [he,map_add,map_smul,map_smul,h,smul_zero,add_zero]

theorem normal_step (ht : ConvexDisplacement.PointSetTransitions (M := M) (fun _ => (S : Set (Model n))))
    (o : S) (i j : Fin G.m) {x y : M} (hx : x ∈ G.U i ∩ G.U j) (hy : y ∈ G.U i ∩ G.U j)
    (s : ℝ) (p : S) (he : chartAt (Model n) (G.base i) y =
      AffineMap.lineMap (chartAt (Model n) (G.base i) x) p.val s) :
    normal S o (chartAt (Model n) (G.base j) y) =
      (1-s) • normal S o (chartAt (Model n) (G.base j) x) := by
  obtain ⟨a,ha,heq⟩ := adapted G S ht i j hx.1 hx.2
  rw [heq y hy,heq x hx,he]
  change normal S o (a.toAffineMap _) = _
  rw [AffineMap.apply_lineMap]
  exact normal_line S o _ _ (ha p.property) s

end ChernAffine.ShortPlane

end

-- H1MotionStep
section

namespace ChernAffine.ShortPlane
open Set Filter Topology OMA.S_wp_chern_s_conjecture_affine_geometry ChernOdd

variable {n : ℕ} {M : Type} [MetricSpace M] [CompactSpace M] [ChartedSpace (Model n) M]
    (G : GoodCover n M) (S : AffineSubspace ℝ (Model n)) (o : S) (Z : Set M)

set_option maxHeartbeats 1000000 in
/-- In a single chart retract a neighborhood of the marked part of the core.
The normal coordinate is multiplied by the same scalar in every common chart. -/
theorem one_step (ht : ConvexDisplacement.PointSetTransitions (M := M) (fun _ => (S : Set (Model n))))
    (hZ : IsClosed Z) (hf : ∀ p : M, (chartAt (Model n) p).IsImage Z (S : Set (Model n)))
    (ε : ℝ) (hε : 0 < ε) (i : Fin G.m) :
    ∃ F : unitInterval × M → M, Continuous F ∧ (∀ x, F (0,x) = x) ∧
      (∀ t x, x ∈ Z → F (t,x) = x) ∧
      (∀ z ∈ G.K i ∩ Z, ∀ᶠ y in 𝓝 z, F (1,y) ∈ Z) ∧
      ∀ x, dist x (F (1,x)) < ε ∧
        ∃ a : ℝ, a ∈ Icc (0:ℝ) 1 ∧ (a = 1 → F (1,x) = x ∧ x ∉ G.K i) ∧
        ∀ j, x ∈ G.U j → F (1,x) ∈ G.U j →
         normal S o (chartAt (Model n) (G.base j) (F (1,x))) =
          a • normal S o (chartAt (Model n) (G.base j) x) := by
  classical
  let _ : Nonempty S := ⟨o⟩
  let e := chartAt (Model n) (G.base i)
  let P := EuclideanGeometry.orthogonalProjection S
  let D (q : M × ℝ) := AffineMap.lineMap (e q.1) (P (e q.1)).val q.2
  have d0 (x : M) : D (x,0) = e x := AffineMap.lineMap_apply_zero _ _
  have dz {x : M} (hx : x ∈ G.U i) (hz : x ∈ Z) (s : ℝ) : D (x,s) = e x := by
    have h : (P (e x)).val = e x := EuclideanGeometry.orthogonalProjection_eq_self_iff.mpr
      ((hf (G.base i) (G.U_subset_source i hx)).mpr hz)
    change AffineMap.lineMap (e x) (P (e x)).val s = e x
    rw [h,AffineMap.lineMap_same_apply]
  have dc {q : M × ℝ} (hx : q.1 ∈ G.U i) : ContinuousAt D q := by
    have he : ContinuousAt (fun v : M × ℝ => e v.1) q :=
      (e.continuousAt (G.U_subset_source i hx)).comp continuousAt_fst
    have hp : ContinuousAt (fun v : M × ℝ => (P (e v.1)).val) q :=
      (continuous_subtype_val.comp P.continuous).continuousAt.comp he
    simp only [D,AffineMap.lineMap_apply_module]
    exact ((continuousAt_const.sub continuousAt_snd).smul he).add (continuousAt_snd.smul hp)
  let W := interior {q : M × ℝ | q.1 ∈ G.U i ∧ D q ∈ e.target ∧
    e.symm (D q) ∈ G.U i ∧ dist q.1 (e.symm (D q)) < ε}
  have hw {x : M} (hx : x ∈ G.U i) {s : ℝ} (hs : D (x,s) = e x) : (x,s) ∈ W := by
    have hd := dc (q := (x,s)) hx
    have hy : D (x,s) ∈ e.target := hs.symm ▸ e.map_source (G.U_subset_source i hx)
    have hc : ContinuousAt (fun q => e.symm (D q)) (x,s) := (e.symm.continuousAt hy).comp hd
    have hid : e.symm (D (x,s)) = x := hs ▸ e.left_inv (G.U_subset_source i hx)
    have hy' : e.symm (D (x,s)) ∈ G.U i := hid.symm ▸ hx
    have hl : dist (x,s).1 (e.symm (D (x,s))) < ε := by simpa [hid] using hε
    apply mem_interior_iff_mem_nhds.mpr
    exact (continuousAt_fst.eventually ((G.isOpen_U i).eventually_mem hx)).and
      ((hd.eventually (e.open_target.eventually_mem hy)).and
        ((hc.eventually ((G.isOpen_U i).eventually_mem hy')).and
          ((continuousAt_fst.dist hc).eventually (gt_mem_nhds hl))))
  obtain ⟨r,hr,hb,hpos,hfull,hoff,hsafe⟩ := localRate (G.K i) (G.U i) Z
    (G.isCompact_K i) hZ W isOpen_interior
    (fun _ _ h => (interior_subset h).1)
    (fun x hx => hw (G.K_subset_U i hx) (d0 x))
    (fun _ hx t _ => hw (G.K_subset_U i hx.1) (dz (G.K_subset_U i hx.1) hx.2 t))
  let R (p : unitInterval × M) := (p.2,(p.1 : ℝ)*r p.2)
  let F (p : unitInterval × M) := if p.2 ∈ G.U i then e.symm (D (R p)) else p.2
  have near (t : unitInterval) {x : M} (hx : x ∈ G.U i) :
      D (R (t,x)) ∈ e.target ∧ F (t,x) ∈ G.U i ∧ dist x (F (t,x)) < ε ∧
        e (F (t,x)) = D (R (t,x)) := by
    simp only [F,if_pos hx]
    by_cases hz : r x = 0
    · simp only [R,hz,mul_zero,d0,e.left_inv (G.U_subset_source i hx),dist_self]
      exact ⟨e.map_source (G.U_subset_source i hx),hx,hε,trivial⟩
    have h := (interior_subset (hsafe x hz t t.property)).2
    exact ⟨h.1,h.2.1,h.2.2,e.right_inv h.1⟩
  have stay (t : unitInterval) (x : M) (h : (t:ℝ) * r x = 0) : F (t,x) = x := by
    by_cases hx : x ∈ G.U i
    · simp only [F,if_pos hx,R,h,d0,e.left_inv (G.U_subset_source i hx)]
    simp [F,hx]
  refine ⟨F,?_,fun x => stay 0 x (zero_mul _),?_,?_,?_⟩
  · rw [continuous_iff_continuousAt]
    rintro ⟨t,x⟩
    by_cases hx : x ∈ G.U i
    · have hR : Continuous R := by unfold R; fun_prop
      have hy : ContinuousAt (fun p => e.symm (D (R p))) (t,x) :=
        ((e.symm.continuousAt (near t hx).1).comp (dc (q := R (t,x)) hx)).comp hR.continuousAt
      apply hy.congr_of_eventuallyEq
      filter_upwards [continuousAt_snd.eventually ((G.isOpen_U i).eventually_mem hx)] with p hp
      simp only [F,if_pos (show p.2 ∈ G.U i from hp)]
    · apply continuousAt_snd.congr_of_eventuallyEq
      filter_upwards [continuousAt_snd.eventually (hoff x hx)] with p hp
      exact stay p.1 p.2 (by rw [show r p.2 = 0 from hp,mul_zero])
  · intro t x hz
    by_cases hx : x ∈ G.U i
    · simp only [F,if_pos hx,R,dz hx hz,e.left_inv (G.U_subset_source i hx)]
    simp [F,hx]
  · intro z hz
    filter_upwards [hfull z hz,(G.isOpen_U i).mem_nhds (G.K_subset_U i hz.1)] with y hy hu
    have hn := near 1 hu
    apply (hf (G.base i) (G.U_subset_source i hn.2.1)).mp
    change e (F (1,y)) ∈ S
    rw [hn.2.2.2]
    simp only [D,R,hy,show ((1 : unitInterval) : ℝ) = 1 from rfl,one_mul,AffineMap.lineMap_apply_one]
    exact (P (e y)).property
  · intro x
    by_cases hx : x ∈ G.U i
    · have hn := near 1 hx
      refine ⟨hn.2.2.1,1-r x,⟨sub_nonneg.mpr (hb x).2,sub_le_self _ (hb x).1⟩,?_,?_⟩
      · intro he
        have h : r x = 0 := by linarith
        exact ⟨stay 1 x (by rw [h,mul_zero]),fun hK => (hpos x hK).ne' h⟩
      · intro j hj hj'
        apply normal_step G S ht o i j ⟨hx,hj⟩ ⟨hn.2.1,hj'⟩ (r x) (P (e x))
        simpa only [D,R,show ((1 : unitInterval) : ℝ) = 1 from rfl,one_mul] using hn.2.2.2
    · have h : F (1,x) = x := if_neg hx
      exact ⟨by simpa [h] using hε,1,⟨zero_le_one,le_rfl⟩,
        fun _ => ⟨h,fun hK => hx (G.K_subset_U i hK)⟩,fun j _ _ => by rw [h,one_smul]⟩

end ChernAffine.ShortPlane

end

-- H1Motion
section

namespace ChernAffine.ShortPlane
open Set Filter Topology OMA.S_wp_chern_s_conjecture_affine_geometry ChernOdd

variable {n : ℕ} {M : Type} [MetricSpace M] [CompactSpace M] [ChartedSpace (Model n) M]
    (G : GoodCover n M) (S : AffineSubspace ℝ (Model n)) (o : S) (Z : Set M)

set_option maxHeartbeats 800000 in
theorem steps (ht : ConvexDisplacement.PointSetTransitions (M := M) (fun _ => (S : Set (Model n))))
    (hZ : IsClosed Z) (hf : ∀ p : M, (chartAt (Model n) p).IsImage Z (S : Set (Model n)))
    (ε : ℝ) (hε : 0 < ε) (l : List (Fin G.m)) :
    ∃ F : unitInterval × M → M, Continuous F ∧ (∀ x, F (0,x) = x) ∧
      (∀ t x, x ∈ Z → F (t,x) = x) ∧
      (∀ z ∈ Z, ∀ i ∈ l, z ∈ G.K i → ∀ᶠ y in 𝓝 z, F (1,y) ∈ Z) ∧
      ∀ x, dist x (F (1,x)) ≤ l.length * ε ∧
        ∀ j, (∀ y, dist x y ≤ l.length * ε → y ∈ G.U j) →
        ∃ a : ℝ, a ∈ Icc (0:ℝ) 1 ∧ (a = 1 → F (1,x) = x ∧ ∀ i ∈ l, x ∉ G.K i) ∧
          normal S o (chartAt (Model n) (G.base j) (F (1,x))) =
          a • normal S o (chartAt (Model n) (G.base j) x) := by
  induction l with
  | nil =>
    refine ⟨Prod.snd,continuous_snd,fun _ => rfl,fun _ _ _ => rfl,by simp,fun x => ⟨by simp,?_⟩⟩
    exact fun j _ => ⟨1,⟨zero_le_one,le_rfl⟩,by simp,by simp⟩
  | cons i l ih =>
    obtain ⟨F,hF,h0,hfix,hcoll,hend⟩ := ih
    obtain ⟨B,hB,b0,bfix,bcoll,bend⟩ := one_step G S o Z ht hZ hf ε hε i
    refine ⟨fun p => B (p.1,F p),hB.comp (continuous_fst.prodMk hF),?_,?_,?_,?_⟩
    · intro x
      simp only [h0,b0]
    · intro t x hx
      simp only [hfix t x hx,bfix t x hx]
    · intro z hz k hk hzk
      rcases List.mem_cons.mp hk with rfl | hk'
      · have hc : Continuous (fun x => F (1,x)) := hF.comp (continuous_const.prodMk continuous_id)
        have h : Tendsto (fun x => F (1,x)) (𝓝 z) (𝓝 z) :=
          by
            have hh : Tendsto (fun x => F (1,x)) (𝓝 z) (𝓝 (F (1,z))) := hc.continuousAt
            rwa [hfix 1 z hz] at hh
        exact h.eventually (bcoll z ⟨hzk,hz⟩)
      · filter_upwards [hcoll z hz k hk' hzk] with y hy
        rwa [bfix 1 _ hy]
    · intro x
      obtain ⟨hd,hj⟩ := hend x
      obtain ⟨hb,b,hbI,hbe,hbj⟩ := bend (F (1,x))
      have hlen : ((i::l).length : ℝ)*ε = l.length*ε+ε := by
        rw [List.length_cons,Nat.cast_succ,add_mul,one_mul]
      have htotal : dist x (B (1,F (1,x))) ≤ (i::l).length*ε :=
        (dist_triangle x (F (1,x)) _).trans (hlen.symm ▸ add_le_add hd hb.le)
      refine ⟨htotal,?_⟩
      intro j hj'
      have hsmall : (l.length : ℝ)*ε ≤ (i::l).length*ε := by rw [hlen]; linarith
      obtain ⟨a,ha,hae,ha'⟩ := hj j (fun y hy => hj' y (hy.trans hsmall))
      have hba := mul_le_of_le_one_left ha.1 hbI.2
      have hab := mul_le_of_le_one_right hbI.1 ha.2
      refine ⟨b*a,⟨mul_nonneg hbI.1 ha.1,hba.trans ha.2⟩,?_,?_⟩
      · intro he
        obtain ⟨hfx,hmiss⟩ := hae (le_antisymm ha.2 (he ▸ hba))
        obtain ⟨hbx,hbi⟩ := hbe (le_antisymm hbI.2 (he ▸ hab))
        refine ⟨hbx.trans hfx,?_⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk'
        · rwa [← hfx]
        exact hmiss k hk'
      · rw [hbj j (hj' _ (hd.trans hsmall)) (hj' _ htotal),ha',mul_smul]

/-- Every fixed point is contained in an open set sent into the marked locus. -/
theorem motion (ht : ConvexDisplacement.PointSetTransitions (M := M) (fun _ => (S : Set (Model n))))
    (hZ : IsClosed Z) (hf : ∀ p : M, (chartAt (Model n) p).IsImage Z (S : Set (Model n)))
    (o' : S) (H : GoodCover n M) :
    ∃ F : unitInterval × M → M, Continuous F ∧ (∀ x, F (0,x) = x) ∧
      (∀ t x, x ∈ Z → F (t,x) ∈ Z) ∧
      ∀ x, F (1,x) = x → x ∈ interior ((fun y => F (1,y)) ⁻¹' Z) := by
  classical
  have hc : univ ⊆ ⋃ j, H.U j := fun x _ => mem_iUnion.mpr (H.cover_U x)
  obtain ⟨δ,hδ,hr⟩ := lebesgue_number_lemma_of_metric isCompact_univ H.isOpen_U hc
  let l := (Finset.univ : Finset (Fin H.m)).toList
  let ε := δ / (l.length+1 : ℝ)
  have he : 0 < ε := by unfold ε; positivity
  have hl : (l.length : ℝ)*ε < δ := by
    have hh : ((l.length:ℝ)+1)*ε = δ := mul_div_cancel₀ _ (by positivity)
    linarith
  obtain ⟨F,hF,h0,hfix,hcoll,hend⟩ := steps H S o' Z ht hZ hf ε he l
  refine ⟨F,hF,h0,fun t x hx => by rwa [hfix t x hx],?_⟩
  intro x hx
  obtain ⟨j,hj⟩ := hr x (mem_univ _)
  obtain ⟨a,_,heq,hscale⟩ := (hend x).2 j (fun y hy =>
    hj (Metric.mem_ball.mpr (by rw [dist_comm]; exact hy.trans_lt hl)))
  obtain ⟨i,hi⟩ := H.cover_closed x
  have him : i ∈ l := by simp [l]
  have hne : a ≠ 1 := fun ha => (heq ha).2 i him hi
  rw [hx] at hscale
  have hz : x ∈ Z := by
    apply (hf (H.base j) (H.U_subset_source j (hj (Metric.mem_ball_self hδ)))).mp
    apply (normal_zero S o' _).mp
    have hs : (1-a) • normal S o' (chartAt (Model n) (H.base j) x) = 0 := by
      rw [sub_smul,one_smul,sub_eq_zero]
      exact hscale
    exact (smul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr hne.symm)
  exact mem_interior_iff_mem_nhds.mpr (hcoll x hz i him hi)

end ChernAffine.ShortPlane

end

-- H1Final
namespace ChernAffine.ShortPlane
open ChernOdd ListChain OMA.S_wp_chern_s_conjecture_affine_geometry

theorem relative : RelativeNerve := by
  intro n M top haus countable compact conn charts ha S hs ht Z hZ hf
  have : TopologicalSpace.MetrizableSpace M :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable M
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨H⟩ := exists_goodCover n M ha
  obtain ⟨F,hF,h0,hfix,hcoll⟩ := motion S Z ht hZ hf hs.to_subtype.some H
  exact exists_equal_weight_cover Z S hf ha F hF h0 hfix hcoll

end ChernAffine.ShortPlane

theorem OMA.solution : OMA.R_wp_chern_s_conjecture_affine_geometry_R1.H1 := by
  exact ChernAffine.ShortPlane.h1_of_relative ChernAffine.ShortPlane.relative
