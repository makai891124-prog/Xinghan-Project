import RelayCount
namespace Xinghan.Relay
open PrimeStep PeakDescent PrimeRows Orbit Absorb Late InfiniteRows Finset Force Recede Near Pedigree
open scoped Classical
variable {x y u v r s t p q m n k h B H R d a b i j l M : ℕ}
variable {A V U F T J Z : Finset ℕ}


noncomputable def kids (r : ℕ) :=
  (range r).filter (Ray r)

theorem kid (a : 2 < r) : x ∈ kids r ↔ Fall r x := by
  constructor
  · intro w
    exact (ray_iff a).mp (mem_filter.mp w).2
  exact fun w => mem_filter.mpr ⟨mem_range.mpr w.lt,(ray_iff a).mpr w⟩

def Prior (r x y : ℕ) := ∃ z < r, Ray z x ∧ Ray z y

theorem Prior.symm (v : Prior r x y) : Prior r y x := by
  obtain ⟨z,d,u,w⟩ := v
  exact ⟨_,d,w,u⟩

theorem Prior.link (v : Prior r x y) : Link (r-1) x y := by
  obtain ⟨z,d,u,w⟩ := v
  have a := u.1
  have k : 2 < z := by omega
  exact .down ((ray_iff k).mp w) (by omega) (.up ((ray_iff k).mp u) (by omega) .stop)

noncomputable def blank (r x : ℕ) :=
   (kids r).filter (fun y => ¬ Prior r x y)

def Examine (r x : ℕ) := ∀ y ∈ blank r x, Link (r-1) x y

theorem inspect (v : x ∈ kids r) : Examine r x ↔ ¬Merge r := by
  have g : ∀ y ∈ kids r, Ray r y := fun _ t => (mem_filter.mp t).2
  have z := (g _ v).1
  have k : 2 < r := by omega
  constructor
  · intro h
    have f : ∀ y, Fall r y → Link (r-1) x y := by
      intro y l
      by_cases a : Prior r x y
      · exact a.link
      exact h y (mem_filter.mpr ⟨(kid k).mpr l,a⟩)
    rintro ⟨a,b,p,q,t⟩
    exact t ((f a p).symm.trans (f b q))
  exact fun h y l => by
    by_contra t
    exact h ⟨_,_,(kid k).mp v,(kid k).mp (mem_filter.mp l).1,t⟩

theorem no_kids (q : ¬(kids r).Nonempty) : ¬Merge r := by
  rintro ⟨x,y,f,g,t⟩
  by_cases h : 2 < r
  · exact q ⟨x,(kid h).mpr f⟩
  have a := baseGround (show x ≤ 2 by have := f.lt; omega)
  have b := baseGround (show y ≤ 2 by have := g.lt; omega)
  exact t ((subpath (by have := f.lt; omega) a).trans
    (subpath (by have := g.lt; omega) b).symm)

theorem exact_test :
    (BinaryGoldbach ↔ ParallelogramRigidity) ↔
     ((∀ x, PrimeReach x) → ∀ r, (kids r).Nonempty → ∃ x ∈ kids r, Examine r x) := by
  rw [Absorb.bridge]
  constructor
  · intro g c r v
    obtain ⟨x,h⟩ := v
    refine ⟨_,h,(inspect h).mpr ?_⟩
    intro p
    obtain ⟨m,f⟩ := g ⟨r,p⟩
    exact Absorb.full.mp c _ f
  intro g q
  by_contra l
  have c := Absorb.full.mpr (fun m d => l ⟨m,d⟩)
  obtain ⟨r,u⟩ := q
  obtain ⟨x,h,a⟩ := g c r (by by_contra e;exact no_kids e u)
  exact (inspect h).mp a u

noncomputable def diagonal (r t : ℕ) :=
  (range r).filter (fun x => Ray r x ∧ Ray r (x+t) ∧ ¬Prior r x (x+t))

theorem plain (a : x ∈ diagonal r t) : x ∈ rare r 0 {0,t} := by
  obtain ⟨i,p,q,z⟩ := mem_filter.mp a
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨i,?_⟩,?_⟩
  · simpa using And.intro p q
  by_contra! h
  obtain ⟨d,k⟩ := card_pos.mp h
  obtain ⟨j,b⟩ := mem_filter.mp k
  have w := mem_Icc.mp j
  have := q.1
  exact z ⟨r-d,by omega,by simpa using b 0 (by simp),b t (by simp)⟩

theorem diagonal_bound (a : Roth r h) (t : ℕ) : (diagonal r t).card ≤ h := by
  refine a _ (filter_subset _ _) ?_
  intro i p j q l v ij s
  have f : diagonal r t ⊆ row r {0,t} :=
    fun _ k => (mem_filter.mp (plain k)).1
  have x : j-i ∈ choices r {0,t} j :=
    covers f j q _ (by omega) (by omega)
      (by rwa [show j-(j-i)=i by omega]) (by rwa [show j+(j-i)=l by omega])
  have := card_pos.mpr ⟨_,x⟩
  have := (mem_filter.mp (plain q)).2
  omega

theorem all_pairs (a : Roth r h) : (∑ x ∈ kids r,(blank r x).card) ≤ 2*r*h := by
  let Q := (range r).sigma (diagonal r)
  let p : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun i => ⟨i.2,i.2+i.1⟩
  let q : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun i => ⟨i.2+i.1,i.2⟩
  have c : Q.card ≤ r*h := by
    unfold Q
    rw [card_sigma]
    exact (sum_le_sum (fun i _ => diagonal_bound a i)).trans (by simp)
  have j : (kids r).sigma (blank r) ⊆ Q.image p ∪ Q.image q := by
    rintro ⟨x,y⟩ t
    obtain ⟨u,v⟩ := mem_sigma.mp t
    obtain ⟨w,l⟩ := mem_filter.mp v
    obtain ⟨b,g⟩ := mem_filter.mp u
    obtain ⟨d,e⟩ := mem_filter.mp w
    change x ∈ range r at b
    change y ∈ range r at d
    change Ray r x at g
    change Ray r y at e
    change ¬Prior r x y at l
    have := mem_range.mp b
    have := mem_range.mp d
    apply mem_union.mpr
    rcases le_total x y with z | z
    · left
      have f : x+(y-x)=y := by omega
      have i : x ∈ diagonal r (y-x) := mem_filter.mpr ⟨b,g,by rwa [f],by rwa [f]⟩
      exact mem_image.mpr ⟨⟨y-x,x⟩,mem_sigma.mpr ⟨mem_range.mpr (by dsimp;omega),i⟩,
        by simp [p,f]⟩
    right
    have f : y+(x-y)=x := by omega
    have i : y ∈ diagonal r (x-y) :=
      mem_filter.mpr ⟨d,e,by rwa [f],by rw [f];exact fun k => l k.symm⟩
    exact mem_image.mpr ⟨⟨x-y,y⟩,mem_sigma.mpr ⟨mem_range.mpr (by dsimp;omega),i⟩,
      by simp [q,f]⟩
  have f := (card_le_card j).trans (card_union_le _ _)
  rw [card_sigma] at f
  exact (f.trans (Nat.add_le_add (card_image_le.trans c) (card_image_le.trans c))).trans
    (by rw [two_mul,add_mul])

theorem pivot (a : Roth r h) (b : (kids r).Nonempty) :
    ∃ x ∈ kids r, (blank r x).card^2 ≤ 2*r*h ∧ (Examine r x ↔ ¬Merge r) := by
  obtain ⟨x,w,q⟩ := exists_min_image (kids r) (fun i => (blank r i).card) b
  have f := sum_le_sum q
  rw [sum_const,smul_eq_mul] at f
  refine ⟨x,w,?_,inspect w⟩
  rw [pow_two]
  exact (Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))).trans
    (f.trans (all_pairs a))

end Xinghan.Relay
#print axioms Xinghan.Relay.unsafe_count
#print axioms Xinghan.Relay.slice_bound
#print axioms Xinghan.Relay.safe_upper
#print axioms Xinghan.Relay.balance
#print axioms Xinghan.Relay.lower
#print axioms Xinghan.Relay.covers
#print axioms Xinghan.Relay.count
#print axioms Xinghan.Relay.old
#print axioms Xinghan.Relay.conflict
#print axioms Xinghan.Relay.kid
#print axioms Xinghan.Relay.Prior.symm
#print axioms Xinghan.Relay.Prior.link
#print axioms Xinghan.Relay.inspect
#print axioms Xinghan.Relay.no_kids
#print axioms Xinghan.Relay.exact_test
#print axioms Xinghan.Relay.plain
#print axioms Xinghan.Relay.diagonal_bound
#print axioms Xinghan.Relay.all_pairs
#print axioms Xinghan.Relay.pivot
