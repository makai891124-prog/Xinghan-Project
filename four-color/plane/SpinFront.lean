import SpinCut

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


namespace Spin

variable {I : Type} [LinearOrder I] {i j k l : I} {P : I → I → Prop}
variable {a b : Bool} {J : I → Prop} {w : I → Hue}

variable {u : I → V} {E : Finset (V × V)} {A : V → V → Prop}
variable {T U : Tables V} {f : V → Hue} {p : V → Bool} {t : List I}

def kept (u : I → V) (k : I) (f : V → Hue) : I → Hue :=
  fun j => if k ≤ j then f (u j) else (false,false)

variable [Fintype I]

lemma front_batch (z : Batch false A u (live I) T)
    (h : whole (pullDisk A u) (· < k)) (w : I → Hue) :
    Batch false A u (· < k) (T.filter (fun f => kept u k f = w)) := by
  refine ⟨z.eqv,z.disk,h,fun f m => z.agree f (Finset.mem_filter.mp m).1,?_⟩
  intro L t e f m
  obtain ⟨n,r⟩ := Finset.mem_filter.mp m
  refine Finset.mem_filter.mpr ⟨z.stable L t (fun _ _ => trivial) f n,?_⟩
  rw [←r]
  funext i
  by_cases q : k ≤ i
  · have b : ¬ L (u i) := fun a => not_lt_of_ge q (e _ a)
    simp [kept,q,untilAt,b]
  · simp [kept,q]

lemma read_tail (u : I → V) (k : I) (f : V → Hue) :
    weight (f ∘ u) =
      productAt (· < k) (f ∘ u) (productAt (k ≤ ·) (kept u k f) (unitAt 0)) 0 := by
  rw [weight,productAt,line_split k _ (traceList I) (Finset.sortedLT_sort _).pairwise,compose]
  have t : line (k ≤ ·) (traceList I) (f ∘ u) = line (k ≤ ·) (traceList I) (kept u k f) :=
    line_congr (fun i _ m => by simp [kept,m])
  rw [t]
  rfl

theorem lost_before (z : Batch false A u (live I) T)
    (h : whole (pullDisk A u) (· < k)) (m : ∀ f ∈ T, (f (u k)).1 = true) :
    (∑ f ∈ T, weight (f ∘ u)) = 0 := by
  rw [←Finset.sum_fiberwise T (kept u k)]
  apply Finset.sum_eq_zero
  intro w _
  let U := T.filter (fun f => kept u k f = w)
  change (∑ f ∈ U, weight (f ∘ u)) = 0
  rcases U.eq_empty_or_nonempty with e|⟨f,p⟩
  · simp [e]
  obtain ⟨q,r⟩ := Finset.mem_filter.mp p
  have t : (w k).1 = true := by rw [← r];simpa [kept] using m f q
  have d : productAt (k ≤ ·) w (unitAt 0) 0 = 0 :=
    start_zero t (traceList I) (Finset.sortedLT_sort _).pairwise (by simp [traceList])
      _ le_rfl (fun _ a => not_le_of_gt a) _
  have j : X * matrixSum U u (· < k) = matrixSum U u (· < k) * X :=
    slide_sum (front_batch z h w)
  refine Eq.trans ?_ (off_diag j d)
  rw [matrixSum,sum_eval]
  apply Finset.sum_congr rfl
  intro g v
  have p : kept u k g = w := (Finset.mem_filter.mp v).2
  rw [read_tail u k g,p]

end Spin

end Xinghan.Plane
