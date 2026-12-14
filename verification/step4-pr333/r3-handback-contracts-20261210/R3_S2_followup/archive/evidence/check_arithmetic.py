"""Exact rational diagnostics for R3-S2 follow-up; no zero data are manufactured.

Logarithms use a rational atanh series and a proved geometric remainder.
Matrix profiles are explicitly synthetic and only test strictness of restrictions.
"""
from fractions import Fraction as F
import json
from pathlib import Path


def require(condition):
    if not condition:
        raise ValueError("Exact rational certificate check failed")


def log_unit_interval(x, terms=80):
    require(1 <= x <= 2)
    z = (x - 1) / (x + 1)
    value = sum((2 * z ** (2*j+1) / (2*j+1) for j in range(terms)), F(0))
    error = 2 * z ** (2*terms+1) / ((2*terms+1) * (1-z*z))
    return value, value+error


def log_interval(x):
    x = F(x)
    require(x > 0)
    if x < 1:
        lo, hi = log_interval(1/x)
        return -hi, -lo
    k = 0
    while x > 2:
        x /= 2
        k += 1
    lo, hi = log_unit_interval(x)
    l2, h2 = log_unit_interval(F(2))
    lo, hi = lo+k*l2, hi+k*h2
    scale = 10**70
    lower = F((lo.numerator*scale)//lo.denominator, scale)
    upper = F(-((-hi.numerator*scale)//hi.denominator), scale)
    return lower, upper


def single_tail(q, n):
    require(q >= 1 and n >= 5)
    ll, lh = log_interval(F(19, 13))
    al, ah = log_interval(24*q*(n+5))
    return 2*(al+1)/(lh*(n-1)), 2*(ah+1)/(ll*(n-1))


def uniform_boundary_tail(q, n):
    require(q >= 1 and n >= 5)
    ll, lh = log_interval(F(19, 17))
    al, ah = log_interval(24*q*(n+5))
    return 2*(al+1)/(lh*(n-1)), 2*(ah+1)/(ll*(n-1))


def joint_tail(d, n):
    ul, uh = single_tail(18480, n)
    vl, vh = single_tail(18480*d, n)
    return ul+vl, uh+vh


def encode_interval(pair):
    lo, hi = pair
    # Displayed decimals are orientation only; exact rational bounds are retained.
    return {"lower_fraction": str(lo), "upper_fraction": str(hi),
            "lower_decimal": format(float(lo), '.12g'),
            "upper_decimal": format(float(hi), '.12g'),
            "interval_width_lt_1e_60": hi-lo < F(1, 10**60)}


def prime(n):
    return n >= 2 and all(n % k for k in range(2, int(n**0.5)+1))


def cadd(z, w): return z[0]+w[0], z[1]+w[1]
def cneg(z): return -z[0], -z[1]
def cmul(z, w): return z[0]*w[0]-z[1]*w[1], z[0]*w[1]+z[1]*w[0]
def conj(z): return z[0], -z[1]
def norm_sq(z): return z[0]*z[0]+z[1]*z[1]


def residue(u, t):
    # u is a multiplicity, not a purported observation of an L-function zero.
    a, b = F(7, 64)+t*t, -F(3, 4)*t
    den = 3840*(a*a+b*b)
    return F(u)*a/den, -F(u)*b/den


def determinant(m):
    if not m:
        return F(1), F(0)
    out = F(0), F(0)
    for j in range(len(m)):
        sub = [[r[k] for k in range(len(m)) if k != j] for r in m[1:]]
        term = cmul(m[0][j], determinant(sub))
        out = cadd(out, cneg(term) if j % 2 else term)
    return out


def main():
    require(18480 == 16*3*5*7*11)
    require(3840 == 8*2*4*6*10)
    require(F(3840)*F(7, 8)*F(1, 8) == 420)
    require(F(97, 64) < F(247, 200)**2)
    require(F(19, 10)*F(65, 100) == F(247, 200))
    require(F(19, 10)*F(95, 100) == F(361, 200))
    require(F(19, 10)*F(105, 100) < 2)
    require(F(19, 10)*F(17, 20) == F(323, 200))
    require(F(323, 200)**2-F(5, 2) == F(4329, 40000) > 0)
    require(log_interval(F(19, 17))[0] > F(1, 9))
    require(F(100_000_000, 18480) > 5000)
    single = single_tail(18480, 500)
    require(single[1] < F(214, 1000) < F(1, 4))
    single5000 = single_tail(18480, 5000)
    require(single5000[1] < F(3, 125))
    require(F(3, 125) + F(1, 40) == F(49, 1000) < F(1, 20))
    require(24*18480*5005 == 2219817600)
    require(2*(F(87, 4)+1)/(4999*F(777, 2048)) == F(13312, 554889))
    require(F(3, 125)-F(13312, 554889) == F(667, 69361125))
    uniform5000 = uniform_boundary_tail(18480, 5000)
    require(log_interval(2219817600)[1] < F(87, 4))
    require(2*(F(87, 4)+1)/(4999*F(1, 9)) == F(819, 9998))
    require(uniform5000[1] < F(819, 9998) < F(1, 12))
    require(F(1, 12)+F(1, 60) == F(1, 10))
    threshold_log = log_interval(192*18480*10000**3)
    require(threshold_log[1] < 43)
    threshold_tail = F(88*2048, 777*9999)
    require(threshold_tail == F(180224, 7769223) < F(1, 40))
    values = {}
    for d in (9239, 46199, 535919):
        require(prime(d))
        require(d % 18480 == (18479 if d == 535919 else 9239))
        for n in (100, 300, 500, 1000, 5000):
            values[f'd={d},N={n}'] = encode_interval(joint_tail(d, n))
    require(joint_tail(9239, 500)[1] < F(524, 1000))
    require(joint_tail(535919, 500)[1] < F(567, 1000))
    require(F(3)*(1-F(6,7))/(2-F(6,7)) == F(3,8))
    require(F(3,8)*F(5,2) == F(15,16))
    require(F(31,32)-F(15,16) == F(1,32))
    require(F(3)*(1-F(7,8))/(2-F(7,8)) == F(1,3))
    require(F(1,3)*F(5,2) == F(5,6))
    nearhalf_samples = {}
    for beta in (F(51, 100), F(11, 20), F(3, 5), F(3, 4), F(7, 8)):
        amax = (2*beta-1)/(4*(1-beta))
        a = amax/2
        exponent = (3+4*a)*(1-beta)/(2-beta)
        require(amax > a > 0 and exponent < 1)
        require(1-exponent == (2*beta-1)/(2*(2-beta)))
        nearhalf_samples[str(beta)] = {"a_max_strict":str(amax),"chosen_a":str(a),
            "pre_epsilon_density_exponent":str(exponent),"pre_epsilon_saving":str(1-exponent)}
    # A true strictness control: integer counts and exact physical denominator.
    # U(0)=0, U(+/-1/10)=400, U(+/-1/5)=0. Not actual zero data.
    tau = F(1, 10)
    b = residue(400, tau)
    n2 = norm_sq(b)
    require(n2 == F(250000, 457929))
    require(n2 < 1 and 2*n2 > 1)
    matrix = [[(F(1),F(0)), cneg(conj(b)), (F(0),F(0))],
              [cneg(b), (F(1),F(0)), cneg(conj(b))],
              [(F(0),F(0)), cneg(b), (F(1),F(0))]]
    det = determinant(matrix)
    require(det == (F(-42071,457929), F(0)))
    z = [conj(b), (F(1),F(0)), b]
    quad = F(0), F(0)
    for i in range(3):
        for j in range(3):
            quad = cadd(quad, cmul(cmul(conj(z[i]), matrix[i][j]), z[j]))
    require(quad == det)
    for i, j in ((0,1),(1,2),(0,2)):
        minor = determinant([[matrix[i][i],matrix[i][j]],
                             [matrix[j][i],matrix[j][j]]])
        require(minor[1] == 0 and minor[0] > 0)
    # With one remote conjugate pair and small multiplicity all finite PSD
    # tests can hold: the boundary Fourier series has sup <= 2|b| < 1.
    remote = residue(1, F(10))
    require(4*norm_sq(remote) < 1)
    # Uniform phase ratio max: ((a+t²)^2+b²t²)/(a+t²)^2 <=16/7.
    require(1+F(3,4)**2/(4*F(7,64)) == F(16,7))
    # Degree-three determinant phase polynomial is nonnegative on this line.
    a, c = F(7,64), F(3,4)
    require(3*a-c*c == -F(15,64))
    # A finite Fejer test can be stricter than the real-axis U0<=420 bound.
    result = {
        "status": "PASS_EXACT_RATIONAL_DIAGNOSTICS_ONLY",
        "actual_zero_computation_performed": False,
        "specific_prime_twistsAvoid_certified": False,
        "single_untwisted_tail_at_500": encode_interval(single),
        "single_untwisted_tail_at_5000": encode_interval(single5000),
        "uniform_boundary_beta_gt_half": {"geometry_margin":"4329/40000",
            "single_untwisted_tail_at_5000":encode_interval(uniform5000),
            "untwisted_rational_upper":"819/9998", "untwisted_strict_upper":"1/12",
            "chosen_twisted_strict_upper":"1/60", "combined_strict_upper":"1/10",
            "nearhalf_density_examples":nearhalf_samples,
            "right_of_boundary_growth_controlled":False},
        "main_budget": {"untwisted_upper":"3/125", "selected_twist_upper":"1/40",
            "combined_strict_upper":"49/1000", "target":"1/20"},
        "explicit_selected_prime_size_suffices": {"N_floor_sqrt_d_at_least":10000,
            "d_at_least":100000000,"requires_actual_avoidance_through_sqrt_d":True,
            "monotone_tail_majorant_at_10000_upper":str(threshold_tail),
            "log_upper_check":encode_interval(threshold_log)},
        "same_prime_joint_tail_bounds": values,
        "prime_class_check": {"9239":"allowed_class_9239", "46199":"allowed_class_9239",
            "535919":"NOT_ALLOWED_remainder_18479_unconditional_tail_diagnostic_only"},
        "matrix_profile": {"synthetic": True,"tau":"1/10","U0":0,"U_tau":400,"U_2tau":0,
            "b": [str(x) for x in b],"norm_b_squared":str(n2),
            "all_principal_2_by_2_positive":True,"three_by_three_determinant":str(det[0]),
            "negative_quadratic_witness":[[str(x) for x in v] for v in z]},
        "large_frequency_nonzero_profile_passes_all_PSD": {"synthetic":True,
            "tau":10,"U0":0,"U_tau":1,"sufficient_four_norm_squared":str(4*norm_sq(remote))},
        "density_exponents":{"sigma":"6/7","Q_power":2,"height_power":"1/2",
            "bad_count_power":"15/16","absorbed_log_power":"31/32"},
        "method": "All comparisons use Fraction rational arithmetic; log intervals use80 terms of atanh series with geometric remainder."
    }
    out=Path(__file__).with_name('arithmetic_checks.json')
    out.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({"status":result['status'],"single_tail_upper":result['single_untwisted_tail_at_500']['upper_decimal'],
        "joint_d9239_N500_upper":values['d=9239,N=500']['upper_decimal'],
        "joint_d535919_N500_upper":values['d=535919,N=500']['upper_decimal'],
        "matrix_det":str(det[0]),"output":str(out)}))


if __name__ == '__main__':
    main()
