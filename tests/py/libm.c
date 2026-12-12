#include <stdio.h>
#include <math.h>
int main(void)
{
	double z = 0.0, m1 = -1.0;
	printf("%.6f %.6f %.6f %.6f\n", pow(2, 32), sin(1.0), fabs(-2.5), sqrt(2.0));
	printf("%.6f %.6f %.6f %.6f\n", floor(-2.5), ceil(-2.5), fmod(7.5, 2.0), atan2(1.0, -1.0));
	printf("%.6f %.6f %.6f %.6f\n", exp(1.0), log(10.0), log10(1000.0), cos(M_PI));
	printf("%d %d %d %d\n", sqrt(m1) != sqrt(m1), log(z) < -1e300, exp(1000.0) > 1e300, pow(z, -1.0) > 1e300);
	printf("%.6f %.6f %d\n", ldexp(1.5, 4), hypot(3.0, 4.0), pow(-2.0, 0.5) != pow(-2.0, 0.5));
	return 0;
}
