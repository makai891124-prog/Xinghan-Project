import ThirteenBasis

/-! 三角填充的组合规则。所有边按有向出现次数相加。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Ten (Edge Face sides)

variable {V : Type} {E : V → V → Prop} {a b d : V} {A B : List (Edge V)}

def Patched (E : V → V → Prop) (es : List (Edge V)) :=
  ∃ (ts : List (Face V)) (m n : List (Edge V)),
    (∀ t ∈ ts, E t.1 t.2.1 ∧ E t.2.1 t.2.2 ∧ E t.2.2 t.1) ∧
    ((ts.flatMap sides) ++ m ++ m.map Prod.swap).Perm (es ++ n ++ n.map Prod.swap)

theorem Patched.pairs (E : V → V → Prop) (L : List (Edge V)) :
    Patched E (L ++ L.map Prod.swap) :=
  ⟨[],L,[],by simp,by simp⟩

theorem Patched.tri (ab : E a b) (bd : E b d) (da : E d a) :
    Patched E [(a,b),(b,d),(d,a)] :=
  ⟨[(a,b,d)],[],[],by simp [ab,bd,da],by simp [sides]⟩

theorem Patched.add (p : Patched E A) (q : Patched E B) : Patched E (A ++ B) := by
  obtain ⟨s,h,k,m,e⟩ := p
  obtain ⟨t,u,v,n,f⟩ := q
  refine ⟨s ++ t,h ++ u,k ++ v,?_,List.perm_iff_count.mpr ?_⟩
  · intro a ha
    exact (List.mem_append.mp ha).elim (m a) (n a)
  intro z
  have a := List.perm_iff_count.mp e z
  have b := List.perm_iff_count.mp f z
  simp only [List.flatMap_append,List.map_append,List.count_append] at a b ⊢
  omega

theorem Patched.trim (p : Patched E A) (L : List (Edge V))
    (cut : ∀ z, A.count z = B.count z + L.count z + (L.map Prod.swap).count z) :
    Patched E B := by
  obtain ⟨s,h,k,m,e⟩ := p
  refine ⟨s,h,k ++ L,m,List.perm_iff_count.mpr ?_⟩
  intro z
  have a := List.perm_iff_count.mp e z
  specialize cut z
  simp only [List.map_append,List.count_append] at a ⊢
  omega

/-!
# 有限图上可逐边给出的三角形填充证书

树边用两端到根的链相差本边来表示。每条其余边由同一个三角形的
另两条低阶边得到。无需枚举闭路，证书甚至不必写成无重复的路径。
-/

def TriangleOrder (E : V → V → Prop) : Prop :=
  ∃ (R : V → List (Edge V)) (rank : V → V → Nat),
    ∀ a b, E a b →
      R a = (a,b) :: R b ∨ R b = (b,a) :: R a ∨
      ∃ d, E a d ∧ E d b ∧ rank a d < rank a b ∧ rank d b < rank a b

theorem fill_step {H : Graph V} {R : V → List (Edge V)}
    (ab : H.edge a b) (ad : H.edge a d) (db : H.edge d b)
    (p : Patched H.edge ((a,d) :: (R d ++ (R a).map Prod.swap)))
    (q : Patched H.edge ((d,b) :: (R b ++ (R d).map Prod.swap))) :
    Patched H.edge ((a,b) :: (R b ++ (R a).map Prod.swap)) := by
  apply (((Patched.tri ab (H.symm db) (H.symm ad)).add p).add q).trim
    ((b,d) :: (d,a) :: R d)
  intro z
  simp only [List.count_append,List.map_cons,List.count_cons,List.count_nil,Prod.swap_prod_mk]
  omega

theorem fill_trail {R : V → List (Edge V)}
    (edge : ∀ a b, E a b → Patched E ((a,b) :: (R b ++ (R a).map Prod.swap)))
    (walk : Travel E a b A) : Patched E (A ++ R b ++ (R a).map Prod.swap) := by
  induction walk with
  | here a => exact Patched.pairs E (R a)
  | @next a b d es ab _ ih =>
    apply ((edge _ _ ab).add ih).trim (R b)
    intro z
    simp only [List.count_append,List.count_cons]
    omega

theorem TriangleOrder.span {H : Graph V} (cert : TriangleOrder H.edge) :
    TriangleSpan H.edge := by
  obtain ⟨R,rank,step⟩ := cert
  have go (n : Nat) : ∀ a b, H.edge a b → rank a b < n →
      Patched H.edge ((a,b) :: (R b ++ (R a).map Prod.swap)) := by
    induction n with
    | zero => intro a b _ bad; omega
    | succ n ih =>
      intro a b ab k
      rcases step a b ab with e|e|⟨d,ad,db,u,v⟩
      · rw [e]
        exact Patched.pairs _ ((a,b) :: R b)
      · rw [e]
        apply (Patched.pairs H.edge ((b,a) :: R a)).trim []
        intro z
        simp only [List.count_append,List.map_cons,List.map_nil,List.count_nil,List.count_cons,
          Prod.swap_prod_mk]
        omega
      exact fill_step (R := R) ab ad db (ih a d ad (by omega)) (ih d b db (by omega))
  intro a es walk
  apply (fill_trail (R := R) (fun a b e => go (rank a b + 1) a b e (by omega)) walk).trim (R a)
  exact fun z => by simp only [List.count_append]

end Xinghan.Joint
