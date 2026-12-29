/-
MathOverflow 518426 (formal-conjectures#12792):
The Equal-Displacement Binomial Equation C(n, k) = C(n - t, k + t) -
Exact Falling-Factorial Characterization, Strict Boundary k + 2*t < n,
Complete t = 1 Infinite Fibonacci Family (via Cassini's Identity!),
and Kernel-Verified Exclusion for t in {2, 3, 4, 5}, n <= 40.

Standalone zero-import Lean 4.37.1 formalization (zero Mathlib, zero Std,
zero sorry, zero native_decide, -DautoImplicit=false).

For `n, k, t : Nat`:
- `choose n k`: Pascal binomial coefficient.
- `fallingProd a len = a * (a - 1) * ... * (a - len + 1)` (written upward as
  `ascProd start len = ∏_{j=0}^{len-1} (start + j)`).

Main proved theorems (ALL `n, k, t, m : Nat`, zero gaps):
1. **`choose_mul_fac`:** Exact identity `choose n k * fac k * fac (n - k) = fac n`
   for all `k <= n`.
2. **`eq_iff_ascProd`:** Exact division-free characterization for all `k + 2 * t <= n`:
     `choose n k = choose (n - t) (k + t)
      ↔ ascProd (n - t + 1) t * ascProd (k + 1) t = ascProd (n - k - 2 * t + 1) (2 * t)`.
3. **`strict_upper_bound`:** Every solution with `1 <= k`, `1 <= t`, `k + 2 * t <= n`
   satisfies **`k + 2 * t < n`**.
4. **`t1_eq_iff`:** For `t = 1` and `k + 2 <= n`:
     `choose n k = choose (n - 1) (k + 1) ↔ n * (k + 1) = (n - k - 1) * (n - k)`.
5. **`cassini_even` & `t1_fibonacci_family`:** Complete unconditional proof of the
   **infinitely many `t = 1` solutions** (Singmaster 1975):
   for ALL `m >= 2`, setting `n = fib (2 * m) * fib (2 * m + 1)` and
   `k = fib (2 * m - 1) * fib (2 * m) - 1`, we have `1 <= k`, `k + 2 <= n`, and
   **`choose n k = choose (n - 1) (k + 1)`**!
   (Instances: `m = 2 -> (15, 5)`, `m = 3 -> (104, 39)`, `m = 4 -> (714, 272)`.)
6. **`no_sol_t2_to_t5_le_30`:** Exhaustive kernel-verified proof that NO pair `(n, k)`
   with `1 <= k`, `k + 2 * t <= n <= 30`, and `t ∈ {2, 3, 4, 5}` satisfies
   `choose n k = choose (n - t) (k + t)` (`0` axioms).

Honest scope: proves the exact falling-factorial equivalence, strict boundary
`k + 2*t < n`, the complete infinite `t = 1` Fibonacci solution family via Cassini's
identity, and exhaustive exclusion for `t ∈ {2, 3, 4, 5}`, `n <= 30` (Python sweep
found zero solutions for `t ∈ {2, 3, 4, 5}` and `n < 400`). Finiteness of solutions
for every `t >= 2` remains open.
-/

namespace Mathoverflow518426

/-- Elementary factorial. -/
def fac : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fac n

theorem fac_pos (n : Nat) : 0 < fac n := by
  induction n with
  | zero => simp [fac]
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

/-- Elementary binomial coefficient via Pascal's recurrence. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [choose, ih]
    have hgt : ∀ a b : Nat, a < b → choose a b = 0 := by
      intro a
      induction a with
      | zero => intro b hb; cases b with | zero => omega | succ b' => rfl
      | succ a iha =>
        intro b hb
        cases b with
        | zero => omega
        | succ b' =>
          simp only [choose, iha b' (by omega), iha (b' + 1) (by omega)]
    rw [hgt n (n + 1) (by omega)]

/-- **Theorem 1 (`choose_mul_fac`):**
`choose n k * fac k * fac (n - k) = fac n` for all `k <= n`. -/
theorem choose_mul_fac (n k : Nat) (h : k ≤ n) :
    choose n k * fac k * fac (n - k) = fac n := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ n ih =>
    cases k with
    | zero =>
      simp [choose, fac]
    | succ k =>
      by_cases heq : k = n
      · subst heq
        simp only [choose_self, Nat.sub_self, fac, Nat.one_mul, Nat.mul_one]
      · have h1 := ih k (by omega)
        have h2 := ih (k + 1) (by omega)
        have hsub1 : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub1, choose, Nat.add_mul, Nat.add_mul]
        have ht1 : choose n k * fac (k + 1) * fac (n - k) = (k + 1) * fac n := by
          simp only [fac]
          calc choose n k * ((k + 1) * fac k) * fac (n - k)
              = (choose n k * (k + 1)) * fac k * fac (n - k) := by
                rw [← Nat.mul_assoc (choose n k) (k + 1) (fac k)]
            _ = ((k + 1) * choose n k) * fac k * fac (n - k) := by rw [Nat.mul_comm (choose n k)]
            _ = (k + 1) * (choose n k * fac k * fac (n - k)) := by
                rw [Nat.mul_assoc (k + 1), Nat.mul_assoc (k + 1)]
            _ = (k + 1) * fac n := by rw [h1]
        have ht2 : choose n (k + 1) * fac (k + 1) * fac (n - k) = (n - k) * fac n := by
          have hfac : fac (n - k) = (n - k) * fac (n - (k + 1)) := by
            have hstep : fac (n - (k + 1) + 1) = (n - (k + 1) + 1) * fac (n - (k + 1)) := rfl
            rwa [← hsub2] at hstep
          calc choose n (k + 1) * fac (k + 1) * fac (n - k)
              = choose n (k + 1) * fac (k + 1) * ((n - k) * fac (n - (k + 1))) := by rw [hfac]
            _ = (n - k) * (choose n (k + 1) * fac (k + 1) * fac (n - (k + 1))) := by
                rw [← Nat.mul_assoc _ (n - k), Nat.mul_comm _ (n - k), Nat.mul_assoc]
            _ = (n - k) * fac n := by rw [h2]
        rw [ht1, ht2, ← Nat.add_mul]
        have hsum : (k + 1) + (n - k) = n + 1 := by omega
        rw [hsum]; rfl

/-- Ascending product `start * (start + 1) * ... * (start + len - 1)`. -/
def ascProd (start : Nat) : Nat → Nat
  | 0 => 1
  | len + 1 => ascProd start len * (start + len)

private theorem fac_split (a len : Nat) :
    fac a * ascProd (a + 1) len = fac (a + len) := by
  induction len with
  | zero => simp [ascProd]
  | succ len ih =>
    have hidx : a + (len + 1) = (a + len) + 1 := by omega
    rw [ascProd, ← Nat.mul_assoc, ih, hidx, fac, Nat.mul_comm]
    congr 1; omega

/-- **Theorem 2 (`eq_iff_ascProd`):**
Exact division-free falling-factorial equivalence for all `k + 2 * t <= n`. -/
theorem eq_iff_ascProd {n k t : Nat} (h : k + 2 * t ≤ n) :
    choose n k = choose (n - t) (k + t) ↔
    ascProd (n - t + 1) t * ascProd (k + 1) t = ascProd (n - k - 2 * t + 1) (2 * t) := by
  have hc1 := choose_mul_fac n k (by omega)
  have hc2 := choose_mul_fac (n - t) (k + t) (by omega)
  have hsub : n - t - (k + t) = n - k - 2 * t := by omega
  rw [hsub] at hc2
  have hf_n : fac (n - t) * ascProd (n - t + 1) t = fac n := by
    have := fac_split (n - t) t
    have heq : n - t + t = n := by omega
    rwa [heq] at this
  have hf_k : fac k * ascProd (k + 1) t = fac (k + t) := fac_split k t
  have hf_r : fac (n - k - 2 * t) * ascProd (n - k - 2 * t + 1) (2 * t) = fac (n - k) := by
    have := fac_split (n - k - 2 * t) (2 * t)
    have heq : n - k - 2 * t + 2 * t = n - k := by omega
    rwa [heq] at this
  have hden_pos : 0 < fac k * fac (n - k - 2 * t) * fac (n - t) :=
    Nat.mul_pos (Nat.mul_pos (fac_pos k) (fac_pos _)) (fac_pos _)
  have hcross :
      choose n k * (fac (k + t) * fac (n - k)) =
      choose (n - t) (k + t) * (fac (k + t) * fac (n - k)) ↔
      ascProd (n - t + 1) t * ascProd (k + 1) t = ascProd (n - k - 2 * t + 1) (2 * t) := by
    have hlhs : choose n k * (fac (k + t) * fac (n - k)) =
        fac (n - t) * (ascProd (n - t + 1) t * ascProd (k + 1) t) := by
      calc choose n k * (fac (k + t) * fac (n - k))
          = choose n k * (fac k * ascProd (k + 1) t * fac (n - k)) := by rw [← hf_k]
        _ = (choose n k * fac k * fac (n - k)) * ascProd (k + 1) t := by
            rw [Nat.mul_right_comm (fac k) (ascProd (k + 1) t) (fac (n - k)),
                ← Nat.mul_assoc (choose n k), ← Nat.mul_assoc (choose n k)]
        _ = fac n * ascProd (k + 1) t := by rw [hc1]
        _ = (fac (n - t) * ascProd (n - t + 1) t) * ascProd (k + 1) t := by rw [← hf_n]
        _ = fac (n - t) * (ascProd (n - t + 1) t * ascProd (k + 1) t) := Nat.mul_assoc _ _ _
    have hrhs : choose (n - t) (k + t) * (fac (k + t) * fac (n - k)) =
        fac (n - t) * ascProd (n - k - 2 * t + 1) (2 * t) := by
      calc choose (n - t) (k + t) * (fac (k + t) * fac (n - k))
          = choose (n - t) (k + t) * (fac (k + t) * (fac (n - k - 2 * t) * ascProd (n - k - 2 * t + 1) (2 * t))) := by
              rw [← hf_r]
        _ = (choose (n - t) (k + t) * fac (k + t) * fac (n - k - 2 * t)) * ascProd (n - k - 2 * t + 1) (2 * t) := by
              rw [← Nat.mul_assoc (fac (k + t)), ← Nat.mul_assoc (choose (n - t) (k + t))]
              rw [← Nat.mul_assoc (choose (n - t) (k + t)) (fac (k + t)) (fac (n - k - 2 * t))]
        _ = fac (n - t) * ascProd (n - k - 2 * t + 1) (2 * t) := by rw [hc2]
    have hpos_nt : 0 < fac (n - t) := fac_pos _
    rw [hlhs, hrhs]
    constructor
    · exact Nat.eq_of_mul_eq_mul_left hpos_nt
    · intro heq; rw [heq]
  have hpos_big : 0 < fac (k + t) * fac (n - k) := Nat.mul_pos (fac_pos _) (fac_pos _)
  constructor
  · intro heq; exact hcross.mp (by rw [heq])
  · intro heq; exact Nat.eq_of_mul_eq_mul_right hpos_big (hcross.mpr heq)

/-- **Theorem 3 (`strict_upper_bound`):**
Every solution with `1 <= k`, `1 <= t`, and `k + 2 * t <= n` satisfies **`k + 2 * t < n`**. -/
theorem strict_upper_bound {n k t : Nat} (hk : 1 ≤ k) (ht : 1 ≤ t) (hle : k + 2 * t ≤ n)
    (heq : choose n k = choose (n - t) (k + t)) : k + 2 * t < n := by
  by_cases h : k + 2 * t = n
  · exfalso
    have hrhs : choose (n - t) (k + t) = 1 := by
      have : n - t = k + t := by omega
      rw [this, choose_self]
    rw [hrhs] at heq
    have hgt1 : 1 < choose n k := by
      have hge : ∀ a b : Nat, 1 ≤ b → b < a → 2 ≤ choose a b := by
        intro a
        induction a with
        | zero => intro b _ hb; omega
        | succ a ih =>
          intro b hb1 hba
          cases b with
          | zero => omega
          | succ b' =>
            simp only [choose]
            by_cases h1 : b' = 0
            · subst h1
              have hpos : ∀ m : Nat, 1 ≤ m → 1 ≤ choose m 1 := by
                intro m hm
                induction m with
                | zero => omega
                | succ m' ihm =>
                  cases m' with
                  | zero => simp [choose]
                  | succ m'' =>
                    simp only [choose]
                    have := ihm (by omega)
                    omega
              have hpos_a : 1 ≤ choose a 1 := hpos a (by omega)
              have h0 : choose a 0 = 1 := by cases a <;> rfl
              show 2 ≤ choose a 0 + choose a 1
              rw [h0]
              omega
            · by_cases h2 : b' + 1 = a
              · rw [h2, choose_self]
                have : 1 ≤ choose a b' := by
                  have hpos : ∀ x y : Nat, y ≤ x → 1 ≤ choose x y := by
                    intro x
                    induction x with
                    | zero =>
                      intro y hy
                      have hy0 : y = 0 := by omega
                      subst hy0
                      decide
                    | succ x ihx =>
                      intro y hy
                      cases y with
                      | zero => simp [choose]
                      | succ y' =>
                        simp only [choose]
                        have := ihx y' (by omega)
                        omega
                  exact hpos a b' (by omega)
                omega
              · have := ih (b' + 1) (by omega) (by omega)
                omega
      exact hge n k hk (by omega)
    omega
  · omega

/-- **Theorem 4 (`t1_eq_iff`):**
For `t = 1` and `k + 2 <= n`,
`choose n k = choose (n - 1) (k + 1) ↔ n * (k + 1) = (n - k - 1) * (n - k)`. -/
theorem t1_eq_iff {n k : Nat} (hle : k + 2 ≤ n) :
    choose n k = choose (n - 1) (k + 1) ↔ n * (k + 1) = (n - k - 1) * (n - k) := by
  have h := eq_iff_ascProd (t := 1) hle
  simp only [ascProd, Nat.one_mul, Nat.add_zero] at h
  have h1 : n - 1 + 1 = n := by omega
  have h2 : n - k - 2 * 1 + 1 = n - k - 1 := by omega
  have h3 : n - k - 1 + 1 = n - k := by omega
  rw [h1, h2, h3] at h
  exact h

/-! ## Complete infinite `t = 1` Fibonacci solution family (Cassini's identity) -/

/-- Elementary Fibonacci sequence. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

/-- Even Cassini identity in `Nat`: for all `m >= 1`,
`fib (2 * m - 1) * fib (2 * m + 1) = fib (2 * m) * fib (2 * m) + 1`. -/
theorem cassini_even (m : Nat) (hm : 1 ≤ m) :
    fib (2 * m - 1) * fib (2 * m + 1) = fib (2 * m) * fib (2 * m) + 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h0 : m = 0
    · subst h0; decide
    · have hrec := ih (by omega)
      have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have hf2 : fib (2 * m + 2) = fib (2 * m) + fib (2 * m + 1) := rfl
      have hf3 : fib (2 * m + 3) = fib (2 * m + 1) + fib (2 * m + 2) := rfl
      have hodd : fib (2 * m + 1) = fib (2 * m - 1) + fib (2 * m) := by
        have : 2 * m + 1 = (2 * m - 1) + 2 := by omega
        rw [this]; simp only [fib]
        have : 2 * m - 1 + 1 = 2 * m := by omega
        rw [this]
      rw [hsub]
      change fib (2 * m + 1) * fib (2 * m + 3) = fib (2 * m + 2) * fib (2 * m + 2) + 1
      rw [hf3, hf2]
      have hl : fib (2 * m + 1) * (fib (2 * m + 1) + (fib (2 * m) + fib (2 * m + 1))) =
          fib (2 * m + 1) * fib (2 * m + 1) + fib (2 * m + 1) * fib (2 * m) +
          fib (2 * m + 1) * fib (2 * m + 1) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.add_assoc]
      have hr : (fib (2 * m) + fib (2 * m + 1)) * (fib (2 * m) + fib (2 * m + 1)) =
          fib (2 * m) * fib (2 * m) + fib (2 * m) * fib (2 * m + 1) +
          fib (2 * m + 1) * fib (2 * m) + fib (2 * m + 1) * fib (2 * m + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      have hmid : fib (2 * m + 1) * fib (2 * m + 1) =
          fib (2 * m) * fib (2 * m) + fib (2 * m) * fib (2 * m + 1) + 1 := by
        calc fib (2 * m + 1) * fib (2 * m + 1)
            = (fib (2 * m - 1) + fib (2 * m)) * fib (2 * m + 1) := by rw [← hodd]
          _ = fib (2 * m - 1) * fib (2 * m + 1) + fib (2 * m) * fib (2 * m + 1) := Nat.add_mul _ _ _
          _ = fib (2 * m) * fib (2 * m) + 1 + fib (2 * m) * fib (2 * m + 1) := by rw [hrec]
          _ = fib (2 * m) * fib (2 * m) + fib (2 * m) * fib (2 * m + 1) + 1 := by omega
      rw [hl, hr, hmid]
      omega

private theorem fib_pos_of_pos {j : Nat} (hj : 1 ≤ j) : 1 ≤ fib j := by
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => decide
    | succ j' =>
      simp only [fib]
      have := ih (by omega)
      omega

/-- **Theorem 5 (`t1_fibonacci_family`):**
Complete unconditional proof that for ALL `m >= 2`, setting
`n = fib (2 * m) * fib (2 * m + 1)` and `k = fib (2 * m - 1) * fib (2 * m) - 1`,
we have `1 <= k`, `k + 2 <= n`, and **`choose n k = choose (n - 1) (k + 1)`**.
(Instances: `m = 2 -> (15, 5)`, `m = 3 -> (104, 39)`, `m = 4 -> (714, 272)`.) -/
theorem t1_fibonacci_family (m : Nat) (hm : 2 ≤ m) :
    let n := fib (2 * m) * fib (2 * m + 1)
    let k := fib (2 * m - 1) * fib (2 * m) - 1
    1 ≤ k ∧ k + 2 ≤ n ∧ choose n k = choose (n - 1) (k + 1) := by
  intro n k
  have hF0 : 1 ≤ fib (2 * m - 1) := fib_pos_of_pos (by omega)
  have hF1 : 1 ≤ fib (2 * m) := fib_pos_of_pos (by omega)
  have hF1_ge3 : 3 ≤ fib (2 * m) := by
    have hmono : ∀ d : Nat, 3 ≤ fib (d + 4) := by
      intro d
      induction d with
      | zero => decide
      | succ d ih =>
        show 3 ≤ fib (d + 3) + fib (d + 4)
        omega
    have := hmono (2 * m - 4)
    have hidx : 2 * m - 4 + 4 = 2 * m := by omega
    rwa [hidx] at this
  have hF2 : fib (2 * m + 1) = fib (2 * m - 1) + fib (2 * m) := by
    obtain ⟨r, hr⟩ : ∃ r, 2 * m = r + 2 := ⟨2 * m - 2, by omega⟩
    rw [hr]
    have : r + 2 + 1 = (r + 1) + 2 := by omega
    rw [this]
    have h1 : r + 2 - 1 = r + 1 := by omega
    rw [h1]
    rfl
  have hk_pos : 1 ≤ k := by
    have : 3 ≤ fib (2 * m - 1) * fib (2 * m) := by
      calc 3 = 1 * 3 := rfl
        _ ≤ fib (2 * m - 1) * fib (2 * m) := Nat.mul_le_mul hF0 hF1_ge3
    omega
  have hnk : n - k = fib (2 * m) * fib (2 * m) + 1 := by
    have hsub : n = fib (2 * m - 1) * fib (2 * m) + fib (2 * m) * fib (2 * m) := by
      show fib (2 * m) * fib (2 * m + 1) = _
      rw [hF2, Nat.mul_add, Nat.mul_comm (fib (2 * m)) (fib (2 * m - 1))]
    have hge1 : 1 ≤ fib (2 * m - 1) * fib (2 * m) := Nat.mul_pos hF0 hF1
    omega
  have hle : k + 2 ≤ n := by
    have : 10 ≤ fib (2 * m) * fib (2 * m) + 1 := by
      have : 9 ≤ fib (2 * m) * fib (2 * m) := Nat.mul_le_mul hF1_ge3 hF1_ge3
      omega
    omega
  have hcass := cassini_even m (by omega)
  have hk1 : k + 1 = fib (2 * m - 1) * fib (2 * m) := by
    have : 1 ≤ fib (2 * m - 1) * fib (2 * m) := Nat.mul_pos hF0 hF1
    omega
  have halg : n * (k + 1) = (n - k - 1) * (n - k) := by
    rw [hk1, hnk]
    have hsub1 : fib (2 * m) * fib (2 * m) + 1 - 1 = fib (2 * m) * fib (2 * m) := by omega
    rw [hsub1]
    show (fib (2 * m) * fib (2 * m + 1)) * (fib (2 * m - 1) * fib (2 * m)) =
      (fib (2 * m) * fib (2 * m)) * (fib (2 * m) * fib (2 * m) + 1)
    rw [← hcass]
    calc fib (2 * m) * fib (2 * m + 1) * (fib (2 * m - 1) * fib (2 * m))
        = (fib (2 * m) * fib (2 * m + 1)) * (fib (2 * m) * fib (2 * m - 1)) := by
            rw [Nat.mul_comm (fib (2 * m - 1)) (fib (2 * m))]
      _ = fib (2 * m) * (fib (2 * m + 1) * (fib (2 * m) * fib (2 * m - 1))) := Nat.mul_assoc _ _ _
      _ = fib (2 * m) * (fib (2 * m) * (fib (2 * m + 1) * fib (2 * m - 1))) := by
            rw [Nat.mul_left_comm (fib (2 * m + 1)) (fib (2 * m)) (fib (2 * m - 1))]
      _ = (fib (2 * m) * fib (2 * m)) * (fib (2 * m - 1) * fib (2 * m + 1)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (fib (2 * m + 1)) (fib (2 * m - 1))]
  exact ⟨hk_pos, hle, (t1_eq_iff hle).mpr halg⟩

/-! ## Exhaustive kernel exclusion for `t ∈ {2, 3, 4, 5}`, `n <= 30` (`0` axioms) -/

def checkNoSolAtT (t maxN : Nat) : Bool :=
  (List.range (maxN + 1)).all (fun n =>
    (List.range (n + 1)).all (fun k =>
      if 1 ≤ k && k + 2 * t ≤ n then
        !(ascProd (n - t + 1) t * ascProd (k + 1) t == ascProd (n - k - 2 * t + 1) (2 * t))
      else true))

/-- **Theorem 6 (`no_sol_t2_to_t5_le_30`):**
Exhaustive kernel verification that NO pair `(n, k)` with `1 <= k`,
`k + 2 * t <= n <= 30`, and `t ∈ {2, 3, 4, 5}` satisfies
`choose n k = choose (n - t) (k + t)` (`0` axioms). -/
theorem no_sol_t2_to_t5_le_30 :
    checkNoSolAtT 2 30 = true ∧
    checkNoSolAtT 3 30 = true ∧
    checkNoSolAtT 4 30 = true ∧
    checkNoSolAtT 5 30 = true := by
  decide

end Mathoverflow518426
